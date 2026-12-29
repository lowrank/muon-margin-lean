module

public import MuonMargin.FixedPreparation
import Mathlib.Tactic.FunProp

/-! # Continuity and bounds for the finite-count error -/

@[expose] public section
open Set Filter MeasureTheory Polynomial
open scoped Topology
namespace MuonMargin

variable {m r n : ℕ}

noncomputable def meanUpdate (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) (ε : ℝ)
    (I : Finset ℕ) (w : FMatrix m r) :=
  (I.card : ℝ)⁻¹ • ∑ i ∈ I, polynomialUpdate p A ε i w

noncomputable def meanError (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) (ε μ g : ℝ)
    (I : Finset ℕ) (w : FMatrix m r) :=
  let D := meanUpdate p A ε I w
  max (opNorm D - μ) 0 + max (μ*g - inner ℝ (meanData A 1 w) D) 0

theorem meanError_tendsto (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) {ε μ g : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (v : FMatrix m r) (hv : opNorm v ≤ 1)
    (sep : ∀ i, g ≤ inner ℝ (A i) v) (I : ℕ → Finset ℕ) {E : Set ℝ}
    (good : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ E → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ))
    (w : FMatrix m r) (regular : RegularGradient A ε E w) :
    Tendsto (fun k ↦ meanError p A ε μ g (I k) w) atTop (𝓝 0) := by
  let z := meanData A 1 w
  let a := gradientScale A ε w
  have inp := scalar_input A w hε
  have lm : Tendsto (fun k ↦ meanUpdate p A ε (I k) w) atTop (𝓝 (μ • compactPolar z)) :=
    orbit_average_polar z p I (a:=a) (fun j hj ↦ good _
      ⟨mul_pos inp.1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj)),inp.2 j⟩ (regular_input regular j))
  have on : opNorm (μ • compactPolar z) ≤ μ := by
    change ‖asOperator m r (μ • compactPolar z)‖ ≤ μ
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hμ]
    exact mul_le_of_le_one_right hμ.le (spectralMap_opNorm z _ (fun j ↦ by norm_num))
  have gs : g ≤ inner ℝ z v := calc
    g = ∑ i, weight A 1 w i * g := by rw [← Finset.sum_mul,sum_weights,one_mul]
    _ ≤ ∑ i, weight A 1 w i * inner ℝ (A i) v := Finset.sum_le_sum (fun i _ ↦
      mul_le_mul_of_nonneg_left (sep i) (weight_nonneg ..))
    _ = _ := by simp [z,meanData,sum_inner,real_inner_smul_left]
  have sg := gs.trans ((support_singular_sum z v).trans
    (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hv))
  have score : μ*g ≤ inner ℝ z (μ • compactPolar z) := by
    rw [real_inner_smul_right,compactPolar,spectralMap_score]
    simpa using mul_le_mul_of_nonneg_left sg hμ.le
  let f (D : FMatrix m r) := max (opNorm D-μ) 0 + max (μ*g-inner ℝ z D) 0
  have co : Continuous f := ((continuous_norm.comp (asOperator m r).continuous_of_finiteDimensional).sub
    continuous_const |>.max continuous_const).add ((continuous_const.sub (continuous_const.inner continuous_id)).max continuous_const)
  have val : f (μ • compactPolar z) = 0 := by simp [f,max_eq_right (sub_nonpos.mpr on),max_eq_right (sub_nonpos.mpr score)]
  rw [← val]; exact co.continuousAt.tendsto.comp lm

theorem meanUpdate_norm_le (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) {ε M : ℝ}
    (hε : 0 < ε) (hM : 1 ≤ M) (maps : MapsTo p (Icc 0 M) (Icc 0 M)) (I : Finset ℕ)
    (hi : I.Nonempty) (w : FMatrix m r) : ‖meanUpdate p A ε I w‖ ≤ Real.sqrt r*M := by
  have cp : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hi
  rw [meanUpdate,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr cp)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr cp.le)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i (_ : i ∈ I) ↦
    (operator_frobenius _).2.trans (mul_le_mul_of_nonneg_left
      (polynomialUpdate_bound A p hε hM maps w i) (Real.sqrt_nonneg _)))) (inv_nonneg.mpr cp.le)).trans
  simp [← mul_assoc,cp.ne']

theorem meanError_bounds (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) {ε M μ g R : ℝ}
    (hε : 0 < ε) (hM : 1 ≤ M) (maps : MapsTo p (Icc 0 M) (Icc 0 M)) (hμ : 0 ≤ μ)
    (hR : ∀ i, ‖A i‖ ≤ R) (I : Finset ℕ) (hi : I.Nonempty) (w : FMatrix m r) :
    0 ≤ meanError p A ε μ g I w ∧ meanError p A ε μ g I w ≤
      Real.sqrt r*M + |μ*g| + R*(Real.sqrt r*M) := by
  let D := meanUpdate p A ε I w
  let J := Real.sqrt r*M
  have hj : 0 ≤ J := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hM)
  have Rpos := (norm_nonneg (A 0)).trans (hR 0)
  have hu : ‖D‖ ≤ J := meanUpdate_norm_le p A hε hM maps I hi w
  have op := (operator_frobenius D).1.trans hu
  have sc := (abs_real_inner_le_norm (meanData A 1 w) D).trans
    (mul_le_mul (mean_upper hR 1 w) hu (norm_nonneg _) Rpos)
  unfold meanError
  refine ⟨add_nonneg (le_max_right ..) (le_max_right ..),?_⟩
  change _ ≤ J + |μ*g| + R*J
  have a : max (opNorm D-μ) 0 ≤ J := max_le (by linarith) hj
  have c : max (μ*g-inner ℝ (meanData A 1 w) D) 0 ≤ |μ*g|+R*J := max_le
    (by linarith [(abs_le.mp sc).1,le_abs_self (μ*g)]) (add_nonneg (abs_nonneg _) (mul_nonneg Rpos hj))
  linarith only [add_le_add a c]

section Continuous
variable {X : Type*} [TopologicalSpace X]

theorem continuous_mean_data {A : X → Fin (n+1) → FMatrix m r} {w : X → FMatrix m r}
    (ha : ∀ i, Continuous (fun x ↦ A x i)) (hw : Continuous w) : Continuous (fun x ↦ meanData (A x) 1 (w x)) := by
  have term (i) : Continuous (fun x ↦ Real.exp (-1*inner ℝ (A x i) (w x))) := (continuous_const.mul ((ha i).inner hw)).rexp
  apply continuous_finsetSum
  intro i _
  exact ((term i).div (continuous_finsetSum _ fun j _ ↦ term j) (fun x ↦ (mass_pos ..).ne')).smul (ha i)

theorem continuous_polynomial_update (Q : ℝ[X]) {A : X → Fin (n+1) → FMatrix m r} {w : X → FMatrix m r}
    (ha : ∀ i, Continuous (fun x ↦ A x i)) (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Continuous (fun x ↦ polynomialUpdate (fun s ↦ s*Q.eval (s^2)) (A x) ε k (w x)) := by
  have co (i) : Continuous (fun x ↦ Real.exp (-1*inner ℝ (A x i) (w x))) := (continuous_const.mul ((ha i).inner hw)).rexp
  have cl : Continuous (fun x ↦ loss (A x) 1 (w x)) := (continuous_finsetSum _ (fun i _ ↦ co i)).div_const _
  have cz := continuous_mean_data ha hw
  have ca := cl.div (continuous_const.add (cl.mul cz.norm))
    (fun x ↦ (add_pos_of_pos_of_nonneg hε (mul_nonneg (loss_pos ..).le (norm_nonneg _))).ne')
  have ce : Continuous (fun x ↦ gradientScale (A x) ε (w x) • rowMatrix (meanData (A x) 1 (w x))) := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    exact ca.mul (((EuclideanSpace.proj j (𝕜:=ℝ)).continuous.comp
      (PiLp.proj _ _ i : FMatrix m r →L[ℝ] EuclideanSpace ℝ (Fin r)).continuous).comp cz)
  have cc : Continuous (fun U : Matrix (Fin m) (Fin r) ℝ ↦ gramResponse (responsePolynomial Q k) U) := by
    unfold gramResponse; fun_prop
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin r))).symm.continuous.comp
    (f := fun x ↦ (polynomialUpdate (fun s ↦ s*Q.eval (s^2)) (A x) ε k (w x)).ofLp)
  apply continuous_pi; intro i
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ)).symm.continuous.comp
    (f := fun x ↦ (polynomialUpdate (fun s ↦ s*Q.eval (s^2)) (A x) ε k (w x) i).ofLp)
  apply continuous_pi; intro j
  change Continuous (fun x ↦ rowMatrix (polynomialUpdate _ (A x) ε k (w x)) i j)
  simp only [polynomialUpdate,responsePolynomial_eval,rowMatrix_response]
  exact ((continuous_apply j).comp (continuous_apply i)).comp (cc.comp ce)

theorem continuous_preparation (Q : ℝ[X]) {A : X → Fin (n+1) → FMatrix m r} {w : X → FMatrix m r}
    {h : X → ℝ} (ha : ∀ i, Continuous (fun x ↦ A x i)) (hw : Continuous w) (hh : Continuous h)
    {ε : ℝ} (hε : 0 < ε) (J N : ℕ) : Continuous (fun x ↦ fixedPreparation
      (fun s ↦ s*Q.eval (s^2)) (A x) ε J (w x) (h x) N) := by
  induction N with
  | zero => exact hw
  | succ N ih => exact ih.add (hh.smul (continuous_polynomial_update Q ha ih hε J))

theorem continuous_mean_error (Q : ℝ[X]) {A : X → Fin (n+1) → FMatrix m r} {w : X → FMatrix m r}
    {g : X → ℝ} (ha : ∀ i, Continuous (fun x ↦ A x i)) (hw : Continuous w) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (μ : ℝ) (I : Finset ℕ) : Continuous (fun x ↦ meanError
      (fun s ↦ s*Q.eval (s^2)) (A x) ε μ (g x) I (w x)) := by
  have md : Continuous (fun x ↦ meanUpdate (fun s ↦ s*Q.eval (s^2)) (A x) ε I (w x)) :=
    (continuous_const (y := ((I.card : ℝ)⁻¹))).smul (continuous_finsetSum I (fun i _ ↦ continuous_polynomial_update Q ha hw hε i))
  exact (((continuous_norm.comp (asOperator m r).continuous_of_finiteDimensional).comp md |>.sub
    continuous_const).max continuous_const).add (((continuous_const.mul hg).sub
      ((continuous_mean_data ha hw).inner md)).max continuous_const)

end Continuous
end MuonMargin
