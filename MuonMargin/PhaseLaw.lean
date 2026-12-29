module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # A finite draw of a trial and a uniform phase -/

public section
open MeasureTheory
namespace MuonMargin

theorem paired_law {A : Type*} [Fintype A] (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (I : A → Finset ℕ) (hi : ∀ a, (I a).Nonempty) :
    ∃ d > 0, ∃ a : Fin d → A, ∃ i : Fin d → ℕ, ∃ ν : PMF (Fin d),
      (∀ c, i c ∈ I (a c)) ∧ ∀ f : A → ℕ → ℝ,
        (∫ c, f (a c) (i c) ∂ν.toMeasure) =
          ∑ a, w a * ((I a).card : ℝ)⁻¹ * ∑ j ∈ I a, f a j := by
  classical
  let C := Σ a : A, ↥(I a)
  let e := Fintype.equivFin C
  let z (c : C) := w c.1 * ((I c.1).card : ℝ)⁻¹
  have zpos c : 0 ≤ z c := mul_nonneg (hw _) (by positivity)
  have cp a : (I a).card ≠ 0 := (Finset.card_pos.mpr (hi a)).ne'
  have sum (f : A → ℕ → ℝ) : (∑ c : C, z c * f c.1 c.2.val) =
      ∑ a, w a * ((I a).card : ℝ)⁻¹ * ∑ j ∈ I a, f a j := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_attach (I a) (fun j ↦ w a * ((I a).card:ℝ)⁻¹ * f a j)
  have one : ∑ c, z c = 1 := by
    simpa [mul_assoc,cp,hw1] using sum (fun _ _ ↦ 1)
  let ν := PMF.ofFintype (fun c ↦ ENNReal.ofReal (z (e.symm c))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ zpos _),e.symm.sum_comp,one,ENNReal.ofReal_one])
  have ne : Nonempty C := by
    by_contra! emp
    let _ := emp
    simp [Finset.univ_eq_empty] at one
  refine ⟨Fintype.card C,Fintype.card_pos_iff.mpr ne,fun c ↦ (e.symm c).1,
    fun c ↦ (e.symm c).2.val,ν,fun c ↦ (e.symm c).2.property,fun f ↦ ?_⟩
  rw [PMF.integral_eq_sum]
  simpa [ν,ENNReal.toReal_ofReal (zpos _),smul_eq_mul] using
    (e.symm.sum_comp (fun c ↦ z c*f c.1 c.2.val)).trans (sum f)

end MuonMargin
