module

public import MuonMargin.Recovery
public import MuonMargin.FourCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite sets of counts and the two errors in the feedback rule -/

@[expose] public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin

/-- For any finite sets of inner counts, convergence of the scalar averages at the
positive singular inputs implies convergence of the averaged matrix responses. -/
theorem orbit_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ)
    (I : ℕ → Finset ℕ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] (a*‖rightPart z j‖)) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ • ∑ i ∈ I k,
      spectralMap (fun s ↦ p^[i] (a*s)) z) atTop (𝓝 (μ • compactPolar z)) := by
  let f (k : ℕ) (s : ℝ) := ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] (a*s)
  have he (k : ℕ) : ((I k).card : ℝ)⁻¹ • ∑ i ∈ I k,
      spectralMap (fun s ↦ p^[i] (a*s)) z = spectralMap (f k) z := by
    unfold spectralMap
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Finset.sum_smul, smul_smul, ← Finset.sum_div, f, mul_div_assoc]
  simp_rw [he]
  unfold compactPolar spectralMap
  rw [Finset.smul_sum]
  apply tendsto_finsetSum
  intro j _
  by_cases hz : ‖rightPart z j‖ = 0
  · simp [hz]
  · simp only [smul_smul]
    simpa only [f, div_eq_mul_inv, one_mul] using
      ((h j hz).div_const ‖rightPart z j‖).smul_const (rightPart z j)

/-- A single count has nonpositive discrepancy in any specified linear functional.
The matrix discrepancy and its effect on the sample score enter the same test. -/
theorem exists_balanced_count {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Finset ℕ} (hI : I.Nonempty) (v : ℕ → E) (z u : E) (q : ℝ) :
    let D := (I.card : ℝ)⁻¹ • ∑ i ∈ I, v i
    ∃ i ∈ I, inner ℝ z (v i-D) + q*inner ℝ u (v i-D) ≤ 0 := by
  intro D
  have hc : (I.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hI).ne'
  have cz : ∑ i ∈ I, (v i-D) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [D]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul, sub_self]
  have hz := congrArg (fun x ↦ inner ℝ z x) cz
  have hu := congrArg (fun x ↦ inner ℝ u x) cz
  simp only [inner_sum, inner_zero_right] at hu hz
  by_contra! h
  have H := Finset.sum_pos h hI
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu, hz] at H
  linarith

/-- The two cumulative discrepancies remain bounded when the steps are square summable,
even if the mean gradient and the set of counts change at every step. -/
theorem feedback_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z v : ℕ → E} {q c η : ℕ → ℝ} {B C : ℝ}
    (hZ : Z 0 = 0) (hq : q 0 = 0) (hη : ∀ t, 0 ≤ η t)
    (zstep : ∀ t, Z (t+1) = Z t + η t • v t) (qstep : ∀ t, q (t+1) = q t + η t*c t)
    (choice : ∀ t, inner ℝ (Z t) (v t) + q t*c t ≤ 0)
    (hv : ∀ t, ‖v t‖^2 + (c t)^2 ≤ B) (hB : 0 ≤ B)
    (budget : ∀ t, ∑ i ∈ Finset.range t, (η i)^2 ≤ C) :
    ∀ t, ‖Z t‖^2 + (q t)^2 ≤ B*C := by
  have energySum (t : ℕ) : ‖Z t‖^2 + (q t)^2 ≤ B*∑ i ∈ Finset.range t, (η i)^2 := by
    induction t with
    | zero => simp [hZ,hq]
    | succ t ih =>
      rw [zstep, qstep, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (hη t), Finset.sum_range_succ]
      nlinarith only [ih, mul_nonpos_of_nonneg_of_nonpos (hη t) (choice t),
        mul_le_mul_of_nonneg_left (hv t) (sq_nonneg (η t))]
  exact fun t ↦ (energySum t).trans (mul_le_mul_of_nonneg_left (budget t) hB)

end MuonMargin
