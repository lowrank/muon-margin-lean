module

public import MuonMargin.Spectral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two diagonal examples in the deterministic block obstruction -/

@[expose] public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin

/-- The examples share score one at the candidate limiting direction diag(1,τ). -/
noncomputable def trapExample (τ b : ℝ) : FMatrix 2 2 := diagonalMatrix (1 - τ*b) b

/-- The two examples have different slopes in the coordinate transverse to diag(1,τ). -/
noncomputable def trapSample (τ l h : ℝ) (i : Fin 2) : FMatrix 2 2 :=
  trapExample τ (if i = 0 then l else h)

theorem trapExample_score (τ b : ℝ) (w : FMatrix 2 2) :
    inner ℝ (trapExample τ b) w = w 0 0 + b * (w 1 1 - τ * w 0 0) := by
  rw [trapExample, diagonal_score_formula]
  ring

theorem trapExample_direction (τ b : ℝ) :
    inner ℝ (trapExample τ b) (diagonalMatrix 1 τ) = 1 := by
  simp [trapExample_score, diagonalMatrix]

theorem trapExample_identity (τ b : ℝ) :
    inner ℝ (trapExample τ b) (diagonalMatrix 1 1) = 1 + (1 - τ)*b := by
  simp [trapExample_score, diagonalMatrix, mul_comm b]

/-- Exact optimum over the whole operator-norm ball, also for nondiagonal competitors. -/
theorem trapSample_optimum {τ l h : ℝ} (hτ : τ ≤ 1) (hl : 0 ≤ l) (hlh : l ≤ h)
    (hpositive : 0 ≤ 1 - τ*l) :
    SpectralOptimum (trapSample τ l h) (1+(1-τ)*l) := by
  constructor
  · refine ⟨diagonalMatrix 1 1, by norm_num [diagonal_opNorm], ?_⟩
    intro i
    unfold trapSample
    rw [trapExample_identity]
    have hi : l ≤ (if i = 0 then l else h) := by split <;> simp_all
    exact add_le_add_right (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hτ)) _
  · intro w
    apply (Finset.inf'_le (fun i ↦ inner ℝ (trapSample τ l h i) w) (Finset.mem_univ 0)).trans
    simp only [trapSample, ite_true, trapExample, diagonal_score_formula]
    have h0 := (le_abs_self (w 0 0)).trans (entry_le_opNorm w 0 0)
    have h1 := (le_abs_self (w 1 1)).trans (entry_le_opNorm w 1 1)
    calc
      _ ≤ (1-τ*l)*opNorm w+l*opNorm w :=
        add_le_add (mul_le_mul_of_nonneg_left h0 hpositive) (mul_le_mul_of_nonneg_left h1 hl)
      _ = _ := by ring

theorem trapSample_direction_score {τ : ℝ} (hτ : |τ| ≤ 1) (l h : ℝ) :
    spectralScore (trapSample τ l h) (diagonalMatrix 1 τ) = 1 := by
  have hm : minScore (trapSample τ l h) (diagonalMatrix 1 τ) = 1 := by
    obtain ⟨i,hi⟩ := minScore_attained (trapSample τ l h) (diagonalMatrix 1 τ)
    exact hi.trans (trapExample_direction ..)
  simp [spectralScore, hm, diagonal_opNorm, max_eq_left hτ]

/-- For the rational family in the counterexample, the limiting direction's
margin and the maximum have an explicitly positive difference. -/
theorem trap_rational_margins (n : ℕ) :
    let τ : ℝ := 1 - (1/2:ℝ)^n
    let l : ℝ := (1/2:ℝ)^30
    let h : ℝ := 2^10
    SpectralOptimum (trapSample τ l h) (1+(1/2:ℝ)^(n+30)) ∧
      spectralScore (trapSample τ l h) (diagonalMatrix 1 τ) = 1 ∧
      1 < 1+(1/2:ℝ)^(n+30) := by
  dsimp only
  have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn : 0 ≤ (1/2:ℝ)^n := by positivity
  have ht : 1-(1/2:ℝ)^n ≤ 1 := by linarith
  constructor
  · have hval : 1 + (1/2:ℝ)^(n+30) =
          1 + (1 - (1 - (1/2:ℝ)^n)) * (1/2:ℝ)^30 := by rw [pow_add]; ring
    rw [hval]
    apply trapSample_optimum ht (by norm_num) (by norm_num)
    have hl : (1/2:ℝ)^30 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity) ht).trans hl)
  · exact ⟨trapSample_direction_score (abs_le.mpr ⟨by linarith, ht⟩) _ _, lt_add_of_pos_right _ (pow_pos (by norm_num) _)⟩

/-- If the transverse coordinate is bounded and the first coordinate diverges,
then their ratio tends to the prescribed slope. -/
theorem trap_coordinate_ratio {x y : ℕ → ℝ} {τ : ℝ} (hx : Tendsto x atTop atTop)
    {C : ℝ} (hy : ∀ᶠ t in atTop, |y t-τ*x t| ≤ C) :
    Tendsto (fun t ↦ y t / x t) atTop (𝓝 τ) := by
  have hz := tendsto_inv_atTop_zero.comp hx
  have small : Tendsto (fun t ↦ |y t - τ*x t| * (x t)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [hx.eventually_gt_atTop 0] with t ht
      positivity
    · filter_upwards [hy, hx.eventually_gt_atTop 0] with t h ht
      exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr ht.le)
    · simpa using (tendsto_const_nhds (x := C)).mul hz
  have habs : Tendsto (fun t ↦ |y t / x t - τ|) atTop (𝓝 0) := by
    apply small.congr'
    filter_upwards [hx.eventually_gt_atTop 0] with t ht
    rw [show y t / x t - τ = (y t - τ*x t)/x t by field_simp, abs_div,
      abs_of_pos ht, div_eq_mul_inv]
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr habs

end MuonMargin
