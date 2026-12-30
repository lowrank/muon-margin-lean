module

public import MuonMargin.FiniteMenu
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Replacing pointwise limits of count errors by a uniform finite mixture -/

public section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace MuonMargin

/-- One finite list of counts and one set of weights works at every point of
a compact family. The offset forces every selected index to be at least b. -/
theorem pointwise_tail_menu {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] (e : ℕ → ContinuousMap X ℝ) (B : ℝ) (bound : ∀ k x, |e k x| ≤ B)
    (conv : ∀ x, Tendsto (fun k => e k x) atTop (𝓝 0)) (b : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ F : Finset ℕ, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x, (∑ i, w i * e (b+i.val) x) < δ := by
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  apply compact_finite_menu (fun k => e (b+k)) δ
  intro μ
  have integral_limit : Tendsto (fun k => ∫ x, e k x ∂(μ : Measure X)) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ : X => B) (fun k => (e k).continuous.aestronglyMeasurable)
      (integrable_const (μ := (μ : Measure X)) B)
      (fun k => Filter.Eventually.of_forall (fun x => (bound k x : ‖e k x‖ ≤ B)))
      (Filter.Eventually.of_forall conv)
  obtain ⟨k,hk,he⟩ := ((eventually_ge_atTop b).and (integral_limit.eventually_lt_const pos)).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨j,he⟩

end MuonMargin
