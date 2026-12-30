module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Choosing exact predecessors and passing to one infinite trajectory -/

public section
open Set
namespace MuonMargin

/-- A continuous transverse update whose displacement is at most d can reach
every target up to its value at a selected upper endpoint, provided the left
endpoint has a reserve of d. The second conclusion locates the predecessor. -/
theorem predecessor_in_interval {f : ℝ → ℝ} {a b target d : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (move : |f a - a| ≤ d) (left : a+d ≤ target) (right : target ≤ f b) :
    ∃ u ∈ Icc a b, f u = target := by
  apply intermediate_value_Icc hab hf
  exact ⟨by linarith [(abs_le.mp move).2],right⟩

/-- A common compact set of starting points and closed constraints for each
finite time suffice for obtaining one trajectory satisfying every constraint. -/
theorem common_initial_state {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} (hc : IsCompact C) (run : ℕ → X → Y)
    (hcont : ∀ t, Continuous (run t)) (allowed : ℕ → Set Y)
    (hclosed : ∀ t, IsClosed (allowed t))
    (finite : ∀ T : ℕ, ∃ x ∈ C, ∀ t ≤ T, run t x ∈ allowed t) :
    ∃ x ∈ C, ∀ t, run t x ∈ allowed t := by
  let stages (T : ℕ) : Set (↥C) := ⋂ t : Fin (T+1), (run t ∘ Subtype.val) ⁻¹' allowed t
  have mem_stages (T : ℕ) (x : ↥C) :
      x ∈ stages T ↔ ∀ t ≤ T, run t x ∈ allowed t := by
    simp only [stages, mem_iInter, mem_preimage, Function.comp_apply]
    exact ⟨fun h t ht => h ⟨t,Nat.lt_succ_iff.mpr ht⟩,
      fun h t => h t (Nat.lt_succ_iff.mp t.isLt)⟩
  have closed (T : ℕ) : IsClosed (stages T) :=
    isClosed_iInter fun t => (hclosed _).preimage ((hcont _).comp continuous_subtype_val)
  let _ : CompactSpace (↥C) := isCompact_iff_compactSpace.mp hc
  have nested (T : ℕ) : stages (T+1) ⊆ stages T := by
    intro x hx
    exact (mem_stages T x).mpr fun t ht =>
      (mem_stages (T+1) x).mp hx t (Nat.le_succ_of_le ht)
  have inhabited (T : ℕ) : (stages T).Nonempty := by
    obtain ⟨x,hx,ht⟩ := finite T
    exact ⟨⟨x,hx⟩,(mem_stages T ⟨x,hx⟩).mpr ht⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    stages nested inhabited (closed 0).isCompact closed
  exact ⟨x,x.property,fun t => (mem_stages t x).mp (mem_iInter.mp hx t) t le_rfl⟩

end MuonMargin
