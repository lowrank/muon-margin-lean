module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Push

/-! # Detecting a bounded orbit from arbitrarily late observations -/

public section
open Set
namespace MuonMargin

/-- For a continuous family of runs, assume that after a high crossing every
later observation is above a lower level. Late visits below that level in a
compact set of initializations imply that a single run never crosses high. -/
theorem compact_escape_test {X : Type*} [TopologicalSpace X] {C : Set X}
    (hc : IsCompact C) (y : ℕ → X → ℝ) (hy : ∀ n, Continuous (y n))
    (lo hi : ℝ) (t₀ : ℕ)
    (persist : ∀ x ∈ C, ∀ t ≥ t₀, hi < y t x → ∀ n ≥ t, lo < y n x)
    (late : ∀ T, ∃ n ≥ T, ∃ x ∈ C, y n x ≤ lo) :
    ∃ x ∈ C, ∀ t ≥ t₀, y t x ≤ hi := by
  classical
  by_contra! every
  let U (t : ℕ) := {x : X | hi < y (t₀+t) x}
  have hopen (t : ℕ) : IsOpen (U t) := isOpen_lt continuous_const (hy _)
  have covers : C ⊆ ⋃ t, U t := by
    intro x hx
    obtain ⟨t,ht,h⟩ := every x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact mem_iUnion.mpr ⟨k,h⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U hopen covers
  obtain ⟨n,hn,x,hx,below⟩ := late (t₀+s.sup id)
  obtain ⟨t,tk⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨ht,above⟩ := mem_iUnion.mp tk
  have step : t₀+t ≤ n := (Nat.add_le_add_left (Finset.le_sup (f := id) ht) t₀).trans hn
  exact (not_lt_of_ge below) (persist x hx (t₀+t) (Nat.le_add_right ..) above n step)

end MuonMargin
