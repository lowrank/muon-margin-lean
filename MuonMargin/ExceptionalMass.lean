module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Algebra.BigOperators.Field

/-! # Exceptional phases of a unit mass split across finitely many channels -/

public section
open Set
open scoped BigOperators
namespace MuonMargin

/-- If all nonzero masses are exceptional and sum to one, their common scale
is a sum of r elements of a countable set. Only countably many log scales work. -/
theorem countable_mass_phases (r : ℕ) (D : Set ℝ) (hD : D.Countable) :
    {θ : ℝ | ∃ u : Fin r → ℝ, (∑ i, u i) = 1 ∧
      ∀ i, u i = 0 ∨ Real.exp θ * u i ∈ D}.Countable := by
  classical
  let S := insert (0:ℝ) D
  have hs : S.Countable := hD.insert _
  let : Countable S := hs.to_subtype
  have count := (Set.countable_range (fun v : Fin r → S ↦ ∑ i, (v i : ℝ))).preimage
    (f := Real.exp) Real.exp_injective
  apply count.mono
  rintro θ ⟨u,hu,hd⟩
  have hit (i : Fin r) : Real.exp θ * u i ∈ S := by
    rcases hd i with h|h
    · simp [S,h]
    · exact mem_insert_of_mem _ h
  refine ⟨fun i ↦ ⟨Real.exp θ * u i,hit i⟩,?_⟩
  change (∑ i, Real.exp θ * u i) = Real.exp θ
  rw [← Finset.mul_sum, hu, mul_one]

end MuonMargin
