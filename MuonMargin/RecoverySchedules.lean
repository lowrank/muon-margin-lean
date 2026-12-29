module

public import MuonMargin.Recovery
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prescribed schedules in the fixed-point theorem and its Newton–Schulz corollary -/

@[expose] public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin

noncomputable def harmonicStep (h : ℝ) (t : ℕ) : ℝ := h/((t:ℝ)+1)

noncomputable def fixedCount (t : ℕ) : ℕ := ⌈Real.log ((t:ℝ)+2)^2⌉₊

noncomputable def cubicCount (t : ℕ) : ℕ := ⌈2*Real.log ((t:ℝ)+2)/Real.log (3/2)⌉₊

private theorem elapsed_harmonic (h : ℝ) (t : ℕ) :
    elapsed (harmonicStep h) t = h * (harmonic t : ℝ) := by
  simp [elapsed, harmonicStep, harmonic, Finset.mul_sum, div_eq_mul_inv]

private theorem harmonic_tendsto {h : ℝ} (hh : 0 < h) :
    Tendsto (elapsed (harmonicStep h)) atTop atTop := by
  have H := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply tendsto_atTop_mono _ (H.const_mul_atTop hh)
  intro t
  rw [elapsed_harmonic]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast log_add_one_le_harmonic t) hh.le

private theorem harmonic_squares (h : ℝ) : Summable (fun t ↦ (harmonicStep h t)^2) := by
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  apply (H.mul_left (h^2)).congr
  intro t
  simp only [harmonicStep, Real.rpow_two, sq_abs, div_pow, mul_one_div]

private theorem harmonic_budget {h q R : ℝ} (hh : 0 < h) (hq : 0 < q) (hR : 0 ≤ R)
    (K : ℕ → ℕ) (hk : ∀ᶠ t : ℕ in atTop,
      (R*h + 1)*Real.log ((t:ℝ)+2) + (K t : ℝ)*Real.log q ≤ 0) :
    Summable (fun t ↦ harmonicStep h t*q^(K t)*Real.exp (R*elapsed (harmonicStep h) t)) := by
  let C := h * Real.exp (R*h)
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  apply (H.mul_left C).of_norm_bounded_eventually_nat
  filter_upwards [hk, eventually_ge_atTop 1] with t ht ht₀
  have htpos : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htime : elapsed (harmonicStep h) t ≤ h*(1+Real.log ((t:ℝ)+2)) := by
    rw [elapsed_harmonic]
    apply mul_le_mul_of_nonneg_left _ hh.le
    exact (harmonic_le_one_add_log t).trans (by gcongr; linarith)
  have he : (K t:ℝ)*Real.log q + R*elapsed (harmonicStep h) t ≤ R*h-Real.log ((t:ℝ)+2) := by
    nlinarith only [mul_le_mul_of_nonneg_left htime hR, ht]
  have hpow : q^(K t)*Real.exp (R*elapsed (harmonicStep h) t) ≤
      Real.exp (R*h)/((t:ℝ)+2) := by
    have ha := Real.exp_le_exp.mpr he
    rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hq _), Real.exp_sub,
      Real.exp_log (by positivity)] at ha
    exact ha
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ harmonicStep h t*q^(K t)*
    Real.exp (R*elapsed (harmonicStep h) t) from mul_nonneg
      (mul_nonneg (div_nonneg hh.le (by positivity)) (pow_nonneg hq.le _)) (Real.exp_pos _).le),
    Real.rpow_two, abs_of_pos (by positivity : 0 < (t:ℝ)+1)]
  calc
    _ = harmonicStep h t*(q^(K t)*Real.exp (R*elapsed (harmonicStep h) t)) := mul_assoc ..
    _ ≤ harmonicStep h t*(Real.exp (R*h)/((t:ℝ)+2)) := mul_le_mul_of_nonneg_left hpow
      (div_nonneg hh.le (by positivity))
    _ ≤ harmonicStep h t*(Real.exp (R*h)/((t:ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hh.le (by positivity))
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
    _ = _ := by dsimp [harmonicStep,C]; field_simp

private theorem fixed_budget {h q R : ℝ} (hh : 0 < h) (hq : q ∈ Set.Ioo (0:ℝ) 1) (hR : 0 ≤ R) :
    Summable (fun t ↦ harmonicStep h t*q^(fixedCount t)*Real.exp (R*elapsed (harmonicStep h) t)) := by
  apply harmonic_budget hh hq.1 hR
  have neg := Real.log_neg hq.1 hq.2
  have H := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [H.eventually_ge_atTop ((R*h+1)/(-Real.log q))] with t ht
  let x := Real.log ((t:ℝ)+2)
  change (R*h+1)/(-Real.log q) ≤ x at ht
  have hx : 0 ≤ x := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have hceil := Nat.le_ceil (x^2)
  have hb := (div_le_iff₀ (neg_pos.mpr neg)).mp ht
  change (R*h+1)*x + (⌈x^2⌉₊:ℝ)*Real.log q ≤ 0
  nlinarith only [mul_le_mul_of_nonneg_right hb hx, mul_le_mul_of_nonpos_right hceil neg.le]

private theorem cubic_budget {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (hr : h*R ≤ 1) :
    Summable (fun t ↦ harmonicStep h t*(2/3:ℝ)^(cubicCount t)*
      Real.exp (R*elapsed (harmonicStep h) t)) := by
  apply harmonic_budget hh (by norm_num) hR
  apply Eventually.of_forall
  intro t
  let x := Real.log ((t:ℝ)+2)
  have hx : 0 ≤ x := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hq : Real.log (2/3) = -Real.log (3/2) := by
    rw [← Real.log_inv]; norm_num
  have hc : 2*x/Real.log (3/2) ≤ (cubicCount t:ℝ) := Nat.le_ceil _
  rw [hq]
  nlinarith only [(div_le_iff₀ hlog).mp hc, mul_le_mul_of_nonneg_right hr hx]

/-- The fixed-point theorem, on every strictly separable sample from an arbitrary initial matrix. -/
theorem fixed_point_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h a b : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε fixedCount (harmonicStep h)) (harmonicStep h) 1 g := by
  obtain ⟨g,hg,ho⟩ := spectralOptimum_exists hs
  obtain ⟨q,hq,halign⟩ := fixed_scalar hp hm h₀ h₁ hi ha hb ha' hb'
  refine ⟨g,hg,ho,polynomial_recovery A w₀ hε hg ho hm hq.1 halign _ _
    (fun t ↦ div_nonneg hh.le (by positivity)) ?_ (harmonic_tendsto hh) (harmonic_squares h)
    (fixed_budget hh hq ((norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)))⟩
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The logarithmic inner count in the comparison corollary, under exactly its step restriction. -/
theorem newton_comparison_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε cubicCount (harmonicStep h)) (harmonicStep h) 1 g := by
  obtain ⟨g,hg,ho⟩ := spectralOptimum_exists hs
  have hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    have hl := (hc x hx).1
    unfold newtonSchulz at hl
    obtain ⟨hxl,hxu⟩ := hx
    exact ⟨by nlinarith only [hl, mul_nonneg hxl (sub_nonneg.mpr
      ((pow_le_pow_left₀ hxl hxu 2).trans (by norm_num : (1:ℝ)^2 ≤ 3)))], (hc x ⟨hxl,hxu⟩).2⟩
  refine ⟨g,hg,ho,polynomial_recovery A w₀ hε hg ho hm (by norm_num)
    (fun k _ hs ↦ newton_comparison hc k hs) _ _ (fun t ↦ div_nonneg hh.le (by positivity))
    ?_ (harmonic_tendsto hh) (harmonic_squares h)
    (cubic_budget hh ((norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)) hr)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The classical cubic itself attains the full spectral margin at the logarithmic count. -/
theorem newton_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun newtonSchulz A w₀ ε cubicCount (harmonicStep h))
        (harmonicStep h) 1 g := by
  apply newton_comparison_recovery A hs w₀ hε hh hr
  intro x hx
  refine ⟨le_rfl, ?_⟩
  unfold newtonSchulz
  nlinarith only [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ x+2 by linarith [hx.1])]

end MuonMargin
