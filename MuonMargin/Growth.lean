module

public import MuonMargin.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section
open Filter
open scoped Topology

namespace MuonMargin

theorem elapsed_succ (η : ℕ → ℝ) (t : ℕ) :
    elapsed η (t+1) = elapsed η t + η t := Finset.sum_range_succ _ _

theorem elapsed_mono {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) : Monotone (elapsed η) :=
  monotone_nat_of_le_succ fun t => by rw [elapsed_succ]; linarith [hη t]

/-- Sum a bound on successive increments over a finite interval. -/
theorem segment {f g : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f (i+1)-f i ≤ g (i+1)-g i) :
    f b - f a ≤ g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have prev := ih (fun i hi hj => h i hi (by omega))
    have step := h b hab (by omega)
    linarith

/-- Exponentially amplified loss eventually remains below a fixed barrier. -/
theorem log_barrier {K : ℕ → ℕ} {η L : ℕ → ℝ} {D v c u : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop)
    (hgrowth : BoundedRise K η D v)
    (hsmall : ∀ᶠ t in atTop, 2*v*η t ≤ 1)
    (hrise : ∀ᶠ t in atTop, L (t+1)-L t ≤ v*η t)
    (hdrop : ∀ᶠ t in atTop, u ≤ c+Real.log slope*(K t:ℝ)+L t →
      L (t+1)-L t ≤ -2*v*η t) :
    ∀ᶠ t in atTop, c+Real.log slope*(K t:ℝ)+L t ≤ u+D+1 := by
  obtain ⟨N₀,hN₀⟩ := hgrowth
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((((eventually_ge_atTop N₀).and hsmall).and hrise).and hdrop)
  let X (t : ℕ) := c+Real.log slope*(K t:ℝ)+L t
  have down (i t : ℕ) (hi : N ≤ i) (hit : i ≤ t)
      (hp : ∀ j, i ≤ j → j < t → u ≤ X j) :
      L t-L i ≤ -2*v*(elapsed η t - elapsed η i) := by
    have hh := segment (f := L) (g := fun a => -2*v*elapsed η a) hit
      (fun j hj ht => by
        have hjN := hN j (hi.trans hj)
        have dd := hjN.2 (hp j hj ht)
        rw [elapsed_succ]
        linarith)
    linarith
  have entry : ∃ i, N ≤ i ∧ X i ≤ u := by
    by_contra! hh
    have hg := hN₀ N
    have hlarge := (tendsto_atTop.1 hinfty)
      (elapsed η N + (D + X N - u + 1)/v)
    obtain ⟨t,ht,hT⟩ := ((eventually_ge_atTop N).and hlarge).exists
    have hdiff := down N t le_rfl ht (fun j hj _ => (hh j hj).le)
    have hcount := hg t (hN N le_rfl).1.1.1 ht
    have hh' := hh t ht
    have haux : (D+X N-u+1)/v ≤ elapsed η t-elapsed η N := by linarith
    have hbound := (div_le_iff₀ hv).1 haux
    dsimp [X] at hh' hbound
    linarith
  obtain ⟨i,hi,he⟩ := entry
  have last (t : ℕ) (ht : i ≤ t) :
      ∃ j, i ≤ j ∧ j ≤ t ∧ X j ≤ u ∧ ∀ k, j < k → k < t → u ≤ X k := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨i,le_rfl,le_rfl,he,fun k h h' => by omega⟩
    | succ t ht ih =>
      by_cases h : X t ≤ u
      · exact ⟨t,ht,by omega,h,fun k h₁ h₂ => by omega⟩
      obtain ⟨j,hj,hjt,hu,hp⟩ := ih
      refine ⟨j,hj,by omega,hu,fun k h₁ h₂ => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with hlt | rfl
      · exact hp k h₁ hlt
      · exact le_of_not_ge h
  refine eventually_atTop.2 ⟨i,fun t ht => ?_⟩
  obtain ⟨j,hj,hjt,hu,hp⟩ := last t ht
  by_cases heq : j=t
  · subst t; dsimp [X] at hu; linarith
  have hjN := hN j (hi.trans hj)
  have hcount := hN₀ j t hjN.1.1.1 hjt
  have hsum := down (j+1) t (by omega) (by omega) (fun k h₁ h₂ => hp k (by omega) h₂)
  rw [elapsed_succ] at hsum
  have hmono := (elapsed_mono hη) (show j+1 ≤ t by omega)
  rw [elapsed_succ] at hmono
  have htime := mul_le_mul_of_nonneg_left hmono hv.le
  dsimp [X] at hu
  have hf := hjN.1.2
  have hs := hjN.1.1.2
  linarith

/-- A bound on count rises over unit intervals gives a linear bound over every interval. -/
theorem boundedRise_of_unit {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hsmall : ∀ᶠ t in atTop, η t ≤ 1/2) (hu : BoundedUnitRise K η) :
    ∃ D v : ℝ, 0 ≤ D ∧ 0 < v ∧ BoundedRise K η D v := by
  obtain ⟨B,N₀,hB⟩ := hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop N₀).and hsmall)
  have hBpos : 0 ≤ B := by simpa using hB N N (hN N le_rfl).1 le_rfl (by simp)
  have hell : 0 < Real.log slope := Real.log_pos (by norm_num [slope])
  have hlong (t : ℕ) : ∀ j, N ≤ j → j ≤ t →
      (K t:ℝ)-(K j:ℝ) ≤ B+2*B*(elapsed η t-elapsed η j) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j hj hjt
      have hmono := elapsed_mono hη hjt
      by_cases hshort : elapsed η t - elapsed η j ≤ 1
      · have h := hB j t (hN j hj).1 hjt hshort
        nlinarith [mul_nonneg hBpos (sub_nonneg.2 hmono)]
      let P (i : ℕ) := j ≤ i ∧ elapsed η t-elapsed η i < 1/2
      have hex : ∃ i, P i := ⟨t,hjt,by simp⟩
      let q := Nat.find hex
      have hq : P q := Nat.find_spec hex
      have hqt : q ≤ t := Nat.find_min' hex ⟨hjt,by simp⟩
      have hjq : j < q := by
        obtain he | hn := eq_or_lt_of_le hq.1
        · rw [← he] at hq; exact False.elim (by linarith [hq.2])
        · exact hn
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
      have hiq : i < Nat.find hex := by change i < q; omega
      have hprev := Nat.find_min hex hiq
      have hhalf : 1/2 ≤ elapsed η t-elapsed η i := by
        by_contra! h
        exact hprev ⟨by omega,h⟩
      have hn := (hN i (by omega)).2
      have hgap := hq.2
      rw [hi,elapsed_succ] at hgap
      have hlast := hB i t (hN i (by omega)).1 (by omega) (by linarith)
      have hearly := ih i (by omega) j hj (by omega)
      have hmul := mul_le_mul_of_nonneg_left hhalf hBpos
      linarith
  refine ⟨Real.log slope*B,2*Real.log slope*B+1,mul_nonneg hell.le hBpos,by positivity,N,?_⟩
  intro j t hj hjt
  have hmain := mul_le_mul_of_nonneg_left (hlong t j hj hjt) hell.le
  have htime := elapsed_mono hη hjt
  linarith

end MuonMargin
