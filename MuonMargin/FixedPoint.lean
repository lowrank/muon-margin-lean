module

public import MuonMargin.Polynomial
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform scalar alignment at an attracting fixed point -/

@[expose] public section
namespace MuonMargin

/-- The classical cubic Newton–Schulz update. -/
noncomputable def newtonSchulz (s : ℝ) : ℝ := (3*s - s^3)/2

/-- A one-step contraction of the odds gives a uniform bound at all inner counts. -/
theorem odds_alignment {p : ℝ → ℝ} (hp : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1))
    {q : ℝ} (hq : 0 ≤ q) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, s*(1-p s) ≤ q*(p s)*(1-s))
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    s*(1-p^[k] s) ≤ q^k := by
  have odds : ∀ i : ℕ, s*(1-p^[i] s) ≤ q^i*(p^[i] s)*(1-s) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      let v := p^[i] s
      have hv := hp.iterate i hs
      change v ∈ Set.Icc (0 : ℝ) 1 at hv
      change s*(1-v) ≤ q^i*v*(1-s) at ih
      rw [Function.iterate_succ_apply', pow_succ]
      change s*(1-p v) ≤ q^i*q*p v*(1-s)
      by_cases hv₀ : v = 0
      · rw [hv₀] at ih
        have hs₀ : s = 0 := by simp at ih; linarith [hs.1]
        rw [hs₀, zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq i) hq) (hp hv).1) (by simp)
      have a := mul_le_mul_of_nonneg_left (h v hv) hs.1
      have b := mul_le_mul_of_nonneg_right ih (mul_nonneg hq (hp hv).1)
      apply le_of_mul_le_mul_left (a := v) ?_ (lt_of_le_of_ne hv.1 (Ne.symm hv₀))
      nlinarith only [a, b]
  exact (odds k).trans (by
    have h₁ : q^k * p^[k] s ≤ q^k := mul_le_of_le_one_right (pow_nonneg hq _) (hp.iterate k hs).2
    exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hq _) (hp.iterate k hs).1)
      (by linarith [hs.1])).trans h₁)

/-- The fixed-point hypotheses imply a geometric, input-uniform deficit.
Differentiability is needed only at the endpoints. -/
theorem fixed_scalar {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    {a b : ℝ} (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s*(1-p^[k] s) ≤ q^k := by
  let A := dslope p 0
  let B := dslope p 1
  have cont (x : ℝ) (hd : DifferentiableAt ℝ p x) : ContinuousOn (dslope p x) (Set.Icc 0 1) := by
    intro y hy
    rcases eq_or_ne y x with rfl | h
    · exact (continuousAt_dslope_same.mpr hd).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h).mpr (hp y hy)
  have hA (s : ℝ) : s*A s = p s := by
    simpa [A, smul_eq_mul, h₀] using sub_smul_dslope p 0 s
  have hB (s : ℝ) : (1-s)*B s = 1-p s := by
    have h := sub_smul_dslope p 1 s
    simp only [smul_eq_mul, h₁] at h
    dsimp [B]; linarith only [h]
  have gap (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < A s ∧ B s < A s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · subst s
      have hA₀ : A 0 = a := (dslope_same _ _).trans ha.deriv
      have hB₀ := hB 0
      rw [h₀] at hB₀
      rw [hA₀]; constructor <;> linarith
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · subst s
      have hB₁ : B 1 = b := (dslope_same _ _).trans hb.deriv
      have hA₁ := hA 1
      rw [h₁] at hA₁
      rw [hB₁]; constructor <;> linarith
    have hs' := hi s ⟨h, h'⟩
    have hg : 1 < A s := by nlinarith only [h, hs', hA s]
    have hl : B s < 1 := by nlinarith only [h', hs', hB s]
    exact ⟨by linarith, hl.trans hg⟩
  have hc : ContinuousOn (fun s ↦ B s / A s) (Set.Icc (0 : ℝ) 1) :=
    (cont 1 hb.differentiableAt).div (cont 0 ha.differentiableAt) (fun s hs ↦ (gap s hs).1.ne')
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc
  let q := max (1/2 : ℝ) (B v / A v)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)
  have hq' : q < 1 := max_lt (by norm_num) ((div_lt_one (gap v hv).1).mpr (gap v hv).2)
  refine ⟨q, ⟨hq,hq'⟩, fun k s hs ↦ odds_alignment hm hq.le ?_ k hs⟩
  intro u hu
  have hh : B u / A u ≤ q := (hmax hu).trans (le_max_right _ _)
  have hbnd := (div_le_iff₀ (gap u hu).1).mp hh
  have hprod := mul_le_mul_of_nonneg_left hbnd (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  nlinarith only [hprod, congrArg (fun z : ℝ ↦ u*z) (hB u),
    congrArg (fun z : ℝ ↦ q*z*(1-u)) (hA u)]

/-- The sharper Newton–Schulz bound also applies to every polynomial lying above the cubic. -/
theorem newton_comparison {p : ℝ → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : s*(1-p^[k] s) ≤ (2/3 : ℝ)^k := by
  have growth (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ≤ newtonSchulz x := by
    unfold newtonSchulz
    nlinarith only [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (by linarith [hx.1] : 0 ≤ 1+x)]
  refine odds_alignment (fun x hx ↦ ⟨(hx.1.trans (growth x hx)).trans (hc x hx).1, (hc x hx).2⟩)
    (by norm_num) ?_ k hs
  intro x hx
  obtain ⟨hxl,hxu⟩ := hx
  have hp := (hc x ⟨hxl,hxu⟩).1
  unfold newtonSchulz at hp
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hxu))
    (show 0 ≤ x+3 by linarith), mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2+x by linarith)]

end MuonMargin
