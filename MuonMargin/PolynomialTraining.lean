module

public import MuonMargin.Components
public import MuonMargin.WidthRatio
public import MuonMargin.FixedPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matrix updates driven by a general scalar polynomial -/

@[expose] public section
open scoped BigOperators
namespace MuonMargin

/-- Apply the scalar response to each singular value of a real rectangular matrix. -/
noncomputable def spectralMap {m r : ℕ} (f : ℝ → ℝ) (z : FMatrix m r) : FMatrix m r :=
  ∑ j, (f ‖rightPart z j‖ / ‖rightPart z j‖) • rightPart z j

/-- Polynomial Muon on the exponential loss, with the stabilizer outside the Frobenius norm. -/
noncomputable def polynomialUpdate {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (ε : ℝ) (k : ℕ) (w : FMatrix m r) : FMatrix m r :=
  let z := meanData A 1 w
  let L := loss A 1 w
  spectralMap (fun s ↦ p^[k] ((L / (ε + L * ‖z‖)) * s)) z

/-- Matrix trajectory (the update in Section 1 of the manuscript). -/
noncomputable def polynomialRun {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) : ℕ → FMatrix m r
  | 0 => w₀
  | t+1 => let w := polynomialRun p A w₀ ε K η t
           w + η t • polynomialUpdate p A ε (K t) w

/-- The operator-norm max-margin value, including its defining optimality property. -/
def SpectralOptimum {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (g : ℝ) : Prop :=
  (∃ v, opNorm v ≤ 1 ∧ ∀ i, g ≤ inner ℝ (A i) v) ∧
    ∀ w, minScore A w ≤ g * opNorm w

theorem polynomialRun_jordan {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    polynomialRun (polynomialQuintic slope (191/40) (4063/2000)) A w₀ ε K η t =
      run (matrixComponents m r) A w₀ 1 ε K η t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [polynomialRun, run, ih, update, polynomialUpdate, spectralMap, direction,
      matrixComponents, one_mul, jordan_iterate]

private theorem row_apply {m r : ℕ} (w : FMatrix m r) (v : EuclideanSpace ℝ (Fin r)) (i : Fin m) :
    (asOperator m r w v) i = inner ℝ (w i) v := by
  change (((Matrix.toLpLin 2 2) (rowMatrix w)) v).ofLp i = _
  rw [Matrix.toLpLin_apply]
  simp [rowMatrix, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

private theorem part_norm {m r : ℕ} (z : FMatrix m r) (j : Fin r) :
    ‖rightPart z j‖ = ‖asOperator m r z (rightBasis z j)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (_ • rightBasis z j) (_ • rightBasis z j) = _
  rw [real_inner_self_eq_norm_sq, norm_smul, (rightBasis z).norm_eq_one, mul_one,
    row_apply, real_inner_comm (z i)]

private theorem images_orthogonal {m r : ℕ} (z : FMatrix m r) {i j : Fin r} (hij : i ≠ j) :
    inner ℝ (asOperator m r z (rightBasis z i)) (asOperator m r z (rightBasis z j)) = 0 := by
  let A := rowMatrix z
  let H := Matrix.isHermitian_conjTranspose_mul_self A
  let e := rightBasis z
  have eig := H.mulVec_eigenvectorBasis j
  have he : (A.conjTranspose * A).toEuclideanLin (e j) = H.eigenvalues j • e j := by
    apply WithLp.ofLp_injective
    exact eig
  change inner ℝ (A.toEuclideanLin (e i)) (A.toEuclideanLin (e j)) = 0
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : A.conjTranspose.toEuclideanLin (A.toEuclideanLin (e j)) =
      (A.conjTranspose * A).toEuclideanLin (e j) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmul, he, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i j]
  simp [hij]

private theorem component_apply {m r : ℕ} (z : FMatrix m r) (j : Fin r)
    (x : EuclideanSpace ℝ (Fin r)) :
    asOperator m r (rightPart z j) x =
      inner ℝ (rightBasis z j) x • asOperator m r z (rightBasis z j) := by
  apply PiLp.ext
  intro i
  rw [row_apply]
  change inner ℝ (inner ℝ (rightBasis z j) (z i) • rightBasis z j) x =
    inner ℝ (rightBasis z j) x * (asOperator m r z (rightBasis z j)) i
  rw [real_inner_smul_left, row_apply, real_inner_comm (z i), mul_comm]

/-- A scalar response bounded in absolute value by one gives an operator-norm contraction. -/
theorem spectralMap_opNorm {m r : ℕ} (z : FMatrix m r) (f : ℝ → ℝ)
    (hf : ∀ j : Fin r, |f ‖rightPart z j‖| ≤ 1) : opNorm (spectralMap f z) ≤ 1 := by
  apply (asOperator m r (spectralMap f z)).opNorm_le_bound zero_le_one
  intro x
  let e := rightBasis z
  let y (j : Fin r) := asOperator m r z (e j)
  let c (j : Fin r) := (f ‖rightPart z j‖ / ‖rightPart z j‖) * inner ℝ (e j) x
  have hmap : asOperator m r (spectralMap f z) x = ∑ j, c j • y j := by
    simp [spectralMap, map_sum, component_apply, c, y, e, smul_smul]
  have sqsum : ‖∑ j, c j • y j‖^2 = ∑ j, (c j)^2 * ‖y j‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, images_orthogonal z hji.symm]; ring
    · simp
  rw [hmap, one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sqsum, ← e.sum_sq_inner_right x]
  apply Finset.sum_le_sum
  intro j _
  have hnorm : ‖y j‖ = ‖rightPart z j‖ := (part_norm z j).symm
  rw [hnorm]
  by_cases hz : ‖rightPart z j‖ = 0
  · simp [hz, sq_nonneg]
  let u := inner ℝ (e j) x
  have hc : c j * ‖rightPart z j‖ = f ‖rightPart z j‖ * u := by
    dsimp [c,u]; field_simp
  rw [← mul_pow, hc, mul_pow]
  have hb := (sq_le_sq).mpr (show |f ‖rightPart z j‖| ≤ |(1:ℝ)| by simpa using hf j)
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg u)]

private theorem inner_right_images {m r : ℕ} (z w : FMatrix m r) :
    inner ℝ z w = ∑ j, inner ℝ (asOperator m r z (rightBasis z j))
      (asOperator m r w (rightBasis z j)) := by
  rw [PiLp.inner_apply]
  simp_rw [PiLp.inner_apply (asOperator m r z _) (asOperator m r w _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply, conj_trivial, row_apply]
  simpa only [real_inner_comm (w i), mul_comm] using
    ((rightBasis z).sum_inner_mul_inner (z i) (w i)).symm

theorem support_singular_sum {m r : ℕ} (z w : FMatrix m r) :
    inner ℝ z w ≤ (∑ j, ‖rightPart z j‖) * opNorm w := by
  rw [inner_right_images, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have h := (asOperator m r w).le_opNorm (rightBasis z j)
  rw [(rightBasis z).norm_eq_one, mul_one] at h
  exact (real_inner_le_norm _ _).trans
    (by rw [part_norm]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem spectralMap_score {m r : ℕ} (z : FMatrix m r) (f : ℝ → ℝ) :
    inner ℝ z (spectralMap f z) = ∑ j, f ‖rightPart z j‖ * ‖rightPart z j‖ := by
  unfold spectralMap
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right]
  have hi := inner_part (matrixComponents m r) z j
  change inner ℝ z (rightPart z j) = _ at hi
  rw [hi]
  by_cases hz : ‖rightPart z j‖ = 0
  · simp [hz, matrixComponents]
  · change _ * ‖rightPart z j‖^2 = _
    field_simp

end MuonMargin
