module

public import MuonMargin.Feedback
public import MuonMargin.NullLevels
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FunProp

/-! # Avoiding exceptional positive singular values on a preparatory curve -/

public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

@[expose] noncomputable def gramTest {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (s : ℝ) :=
  (A.transpose*A-s^2 • (1 : Matrix (Fin r) (Fin r) ℝ)).det

theorem gram_eigenvalue {m r : ℕ} (z : FMatrix m r) (j : Fin r) :
    ‖rightPart z j‖^2 =
      (Matrix.isHermitian_conjTranspose_mul_self (rowMatrix z)).eigenvalues j := by
  let A := rowMatrix z
  let H := Matrix.isHermitian_conjTranspose_mul_self A
  let v := rightBasis z j
  have eig := H.mulVec_eigenvectorBasis j
  have he : (A.conjTranspose * A).toEuclideanLin v = H.eigenvalues j • v := by
    apply WithLp.ofLp_injective
    exact eig
  rw [rightPart_norm,← real_inner_self_eq_norm_sq]
  change inner ℝ (A.toEuclideanLin v) (A.toEuclideanLin v) = H.eigenvalues j
  rw [← LinearMap.adjoint_inner_right,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmul : A.conjTranspose.toEuclideanLin (A.toEuclideanLin v) =
      (A.conjTranspose*A).toEuclideanLin v := by
    simp only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,LinearMap.comp_apply]
  rw [hmul,he,real_inner_smul_right,real_inner_self_eq_norm_sq,(rightBasis z).norm_eq_one,one_pow,mul_one]

theorem gramTest_singular {m r : ℕ} (z : FMatrix m r) (a : ℝ) (j : Fin r) :
    gramTest (a • rowMatrix z) (a*‖rightPart z j‖) = 0 := by
  let A := rowMatrix z
  let H := Matrix.isHermitian_conjTranspose_mul_self A
  let v := rightBasis z j
  have eig := H.mulVec_eigenvectorBasis j
  have sq := gram_eigenvalue z j
  have hz : (⇑v : Fin r → ℝ) ≠ 0 := by
    intro h
    have h₀ : v = 0 := by apply WithLp.ofLp_injective; exact h
    have hh := (rightBasis z).norm_eq_one j
    change ‖v‖ = 1 at hh
    simp [h₀] at hh
  have eq : (a • A).transpose*(a • A) = a^2 • (A.conjTranspose*A) := by
    simp [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨⇑v,hz,?_⟩
  change (((a • A).transpose*(a • A))-(a*‖rightPart z j‖)^2 • 1).mulVec ⇑v = 0
  rw [eq, Matrix.sub_mulVec, Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      mul_pow,sq]
  change (a^2) • ((A.conjTranspose*A).mulVec ⇑(H.eigenvectorBasis j)) -
      (a^2*H.eigenvalues j) • ⇑(H.eigenvectorBasis j) = 0
  rw [eig,smul_smul,sub_self]

theorem gramTest_analyticAt {m r : ℕ} {B : ℝ → Matrix (Fin m) (Fin r) ℝ}
    (ha : ∀ i j t, AnalyticAt ℝ (fun u ↦ B u i j) t) (x : ℝ × ℝ) :
    AnalyticAt ℝ (fun y : ℝ × ℝ ↦ gramTest (B y.1) y.2) x := by
  simp only [gramTest, Matrix.det_apply', Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  apply AnalyticAt.sub
  · apply Finset.analyticAt_fun_sum
    exact fun j _ ↦ ((ha j (σ i) x.1).comp analyticAt_fst).mul
      ((ha j i x.1).comp analyticAt_fst)
  · exact (analyticAt_snd.pow 2).mul analyticAt_const

/-- Every positive singular input avoids the exceptional set at almost every
time if each exceptional level is absent at some time on the analytic curve.
The witness times may differ from one level to the next. -/
theorem regular_spectrum_ae {m r : ℕ} (z : ℝ → FMatrix m r) (a : ℝ → ℝ)
    {E : Set ℝ} (hE : volume E = 0)
    (ha : ∀ l j t, AnalyticAt ℝ (fun u ↦ a u * rowMatrix (z u) l j) t)
    (hne : ∀ s ∈ E, ∃ t, gramTest (a t • rowMatrix (z t)) s ≠ 0) :
    ∀ᵐ t ∂volume, ∀ j : Fin r, a t * ‖rightPart (z t) j‖ ∉ E := by
  let B (t : ℝ) := a t • rowMatrix (z t)
  have null := analytic_null_levels (fun x : ℝ × ℝ ↦ gramTest (B x.1) x.2)
    (gramTest_analyticAt ha) hE hne
  rw [ae_iff]
  apply measure_mono_null _ null
  intro t ht
  change ¬ ∀ j : Fin r, a t * ‖rightPart (z t) j‖ ∉ E at ht
  obtain ⟨j, hj⟩ := not_forall.mp ht
  exact ⟨_, Classical.not_not.mp hj, gramTest_singular (z t) (a t) j⟩

end MuonMargin
