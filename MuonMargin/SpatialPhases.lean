module

public import MuonMargin.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Sampling the phases of one scalar cycle in a single matrix update -/

public section
open Filter
open scoped BigOperators Topology
namespace MuonMargin

/-- Integer repetitions of four input scales give their arithmetic mean at every
permutation of the cycle. The integers depend only on the slope of Jordan's quintic. -/
theorem spatial_cycle_weights :
    ∃ m : Fin 4 → ℕ, (∀ r, 0 < m r) ∧
      ∀ (g : Fin 4 → ℝ) (τ : Equiv.Perm (Fin 4)),
        (∑ r, (m r : ℝ) * slope ^ r.val * g (τ r)) /
          (∑ r, (m r : ℝ) * slope ^ r.val) = (∑ r, g r) / 4 := by
  let m (r : Fin 4) := 6889 ^ (3-r.val) * 2000 ^ r.val
  have mass (r : Fin 4) : (m r : ℝ) * slope ^ r.val = (6889:ℝ)^3 := by
    fin_cases r <;> norm_num [m, slope]
  refine ⟨m, fun r ↦ Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)), ?_⟩
  intro g τ
  simp_rw [mass]
  rw [← Finset.mul_sum, Equiv.sum_comp τ g]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Every neighborhood of the limit of a backward orbit contains starting points for
all phases of its limiting forward cycle. The period is an arbitrary positive integer. -/
theorem phase_access {X : Type*} [TopologicalSpace X] (p : X → X) (hp : Continuous p)
    (v : ℕ → X) {z ξ : X} (back : ∀ j, p (v (j+1)) = v j) (hz : Tendsto v atTop (𝓝 z))
    (h : ℕ) (hh : 0 < h) (cycle : Tendsto (fun n ↦ p^[h*n] (v 0)) atTop (𝓝 ξ))
    (U : Set X) (hU : U ∈ 𝓝 z) (r : ℕ) (hr : r < h) :
    ∃ u ∈ U, Tendsto (fun n ↦ p^[h*n] u) atTop (𝓝 (p^[r] ξ)) := by
  have undo (j : ℕ) : p^[j] (v j) = v 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rwa [Function.iterate_succ_apply, back]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz hU)
  let j := h*(N+1)-r
  have large : N ≤ j := by
    have h₁ : N ≤ h*N := Nat.le_mul_of_pos_left N hh
    dsimp [j]
    rw [Nat.mul_succ]
    omega
  refine ⟨v j, hN j large, (tendsto_add_atTop_iff_nat (N+1)).1 ?_⟩
  have lim := (hp.iterate r).continuousAt.tendsto.comp cycle
  apply lim.congr
  intro n
  have total : h*(n+(N+1)) = r + h*n + j := by
    dsimp [j]
    rw [Nat.mul_add]
    have bound : r ≤ h*(N+1) := by rw [Nat.mul_succ]; omega
    omega
  simp only [Function.comp_apply, total, Function.iterate_add_apply, undo]

end MuonMargin
