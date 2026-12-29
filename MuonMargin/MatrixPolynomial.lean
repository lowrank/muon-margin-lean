module

public import MuonMargin.AnalyticGradient
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-! # The polynomial in a Gram matrix

The Gram expression is independent of the singular basis. It makes each
finite update analytic even when singular values cross or the rank changes. -/

@[expose] public section
open Filter Set Polynomial
open scoped Topology
namespace MuonMargin

/-- If the scalar map is s ↦ s Q(s²), its k-th iterate is s ↦ s Qₖ(s²). -/
noncomputable def responsePolynomial (Q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => let R := responsePolynomial Q k
           R * Q.comp (X * R^2)

theorem responsePolynomial_eval (Q : ℝ[X]) (k : ℕ) (s : ℝ) :
    (fun u : ℝ ↦ u * Q.eval (u^2))^[k] s = s*(responsePolynomial Q k).eval (s^2) := by
  induction k with
  | zero => simp [responsePolynomial]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [responsePolynomial,eval_mul,eval_comp,eval_pow,eval_X,mul_pow]
    ring

noncomputable def gramResponse {m r : ℕ} (Q : ℝ[X]) (B : Matrix (Fin m) (Fin r) ℝ) :=
  B * (∑ k ∈ Finset.range (Q.natDegree+1), Q.coeff k • (B.transpose*B)^k)

private theorem power_on_vector {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ} {v : Fin r → ℝ}
    {s : ℝ} (eig : G.mulVec v = s • v) (k : ℕ) : (G^k).mulVec v = s^k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,eig,smul_smul,pow_succ]

theorem rowMatrix_response {m r : ℕ} (Q : ℝ[X]) (z : FMatrix m r) (a : ℝ) :
    rowMatrix (spectralMap (fun s ↦ a*s*Q.eval ((a*s)^2)) z) = gramResponse Q (a • rowMatrix z) := by
  apply Matrix.toEuclideanLin.injective
  apply (rightBasis z).toBasis.ext
  intro j
  let v := rightBasis z j
  let A := rowMatrix z
  let G := (a • A).transpose*(a • A)
  let s := ‖rightPart z j‖
  have ge : G.mulVec ⇑v = (a*s)^2 • ⇑v := by
    have he := (Matrix.isHermitian_conjTranspose_mul_self A).mulVec_eigenvectorBasis j
    dsimp only [G]
    rw [show (a • A).transpose * (a • A) = a^2 • (A.conjTranspose*A) by
      simp [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two]]
    rw [Matrix.smul_mulVec, mul_pow]
    change a^2 • ((A.conjTranspose*A).mulVec ⇑(rightBasis z j)) = (a^2*s^2) • ⇑v
    have he' : (A.conjTranspose*A).mulVec ⇑(rightBasis z j) =
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues j • ⇑v := he
    rw [he',smul_smul,show s^2 = _ from gram_eigenvalue z j]
  have onBasis := spectralMap_basis_apply z (fun u ↦ a*u*Q.eval ((a*u)^2)) j
  have simple : asOperator m r (spectralMap (fun u ↦ a*u*Q.eval ((a*u)^2)) z) v =
      (a*Q.eval ((a*s)^2)) • asOperator m r z v := by
    rw [onBasis]
    by_cases eq : s = 0
    · have zeroImage : asOperator m r z v = 0 :=
        norm_eq_zero.mp ((rightPart_norm z j).symm.trans eq)
      rw [zeroImage,smul_zero,smul_zero]
    · congr 1; change a*s*Q.eval ((a*s)^2) / s = a*Q.eval ((a*s)^2); field_simp
  apply WithLp.ofLp_injective
  change (rowMatrix _).mulVec ⇑v = (gramResponse Q (a • A)).mulVec ⇑v
  have lhs : (rowMatrix _).mulVec ⇑v = (a*Q.eval ((a*s)^2)) • A.mulVec ⇑v :=
    congrArg WithLp.ofLp simple
  rw [lhs]
  unfold gramResponse
  rw [← Matrix.mulVec_mulVec, Matrix.sum_mulVec]
  change _ = (a • A).mulVec (∑ k ∈ Finset.range (Q.natDegree+1), (Q.coeff k • G^k).mulVec ⇑v)
  simp_rw [Matrix.smul_mulVec,power_on_vector ge,smul_smul,← Finset.sum_smul,← Polynomial.eval_eq_sum_range]
  rw [Matrix.mulVec_smul,smul_smul]

private theorem analytic_gramResponse {m r : ℕ} (Q : ℝ[X]) (B : ℝ → Matrix (Fin m) (Fin r) ℝ)
    {t : ℝ} (ha : ∀ i j, AnalyticAt ℝ (fun u ↦ B u i j) t) (i : Fin m) (j : Fin r) :
    AnalyticAt ℝ (fun u ↦ gramResponse Q (B u) i j) t := by
  let G (u : ℝ) := (B u).transpose*(B u)
  have gram (i j : Fin r) : AnalyticAt ℝ (fun u ↦ G u i j) t := by
    exact Finset.analyticAt_fun_sum Finset.univ (fun l _ ↦ (ha l i).mul (ha l j))
  have power (k : ℕ) (i j : Fin r) : AnalyticAt ℝ (fun u ↦ (G u^k) i j) t := by
    induction k generalizing i j with
    | zero => simpa only [pow_zero] using (analyticAt_const (v := (1 : Matrix (Fin r) (Fin r) ℝ) i j))
    | succ k ih =>
      simp only [pow_succ, Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum Finset.univ (fun l _ ↦ (ih i l).mul (gram l j))
  simp only [gramResponse, Matrix.mul_apply, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (ha i l).mul (Finset.analyticAt_fun_sum _ (fun k _ ↦ analyticAt_const.mul (power k l j)))

/-- Each entry of an actual update is real analytic along an analytic
parameter curve for a separable sample and a positive stabilizer. -/
theorem analytic_update_entry {m r n : ℕ} (Q : ℝ[X]) (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ → FMatrix m r} {t : ℝ} (hw : AnalyticAt ℝ w t) (k : ℕ) (i : Fin m) (j : Fin r) :
    AnalyticAt ℝ (fun u ↦ rowMatrix (polynomialUpdate (fun s ↦ s*Q.eval (s^2)) A ε k (w u)) i j) t := by
  simp only [polynomialUpdate, responsePolynomial_eval, rowMatrix_response]
  exact analytic_gramResponse _ _ (fun i j ↦ analytic_gradient_entry A hs hε hw i j) i j

/-- Entrywise analyticity implies analyticity in the Frobenius matrix space. -/
theorem analyticAt_of_entries {m r : ℕ} {w : ℝ → FMatrix m r} {t : ℝ}
    (hw : ∀ i j, AnalyticAt ℝ (fun u ↦ rowMatrix (w u) i j) t) : AnalyticAt ℝ w t := by
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin r))).symm.toContinuousLinearMap.analyticAt _).comp
    (f := fun u ↦ (w u).ofLp)
  apply AnalyticAt.pi
  intro i
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ)).symm.toContinuousLinearMap.analyticAt _).comp
    (f := fun u ↦ (w u i).ofLp) (AnalyticAt.pi (fun j ↦ hw i j))

end MuonMargin
