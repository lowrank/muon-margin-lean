module

public import MuonMargin.AnalyticGradient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite preliminary trajectory from any initialization

With zero inner iterations the direction is a positive multiple of the
mean signed example. Varying the common step along this analytic iteration
makes every exceptional singular level avoidable. -/

public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

variable {m r n : ℕ}

private noncomputable def descent (A : Fin (n+1) → FMatrix m r) (w₀ : FMatrix m r)
    (h : ℝ) : ℕ → FMatrix m r
  | 0 => w₀
  | t+1 => let w := descent A w₀ h t
           w+h • meanData A 1 w

private theorem descent_analytic (A : Fin (n+1) → FMatrix m r) (w₀ : FMatrix m r)
    (t : ℕ) (v : ℝ) : AnalyticAt ℝ (fun h ↦ descent A w₀ h t) v := by
  induction t with
  | zero => exact analyticAt_const
  | succ t ih => exact ih.add (analyticAt_id.smul (analytic_meanData A ih))

private theorem descent_zero (A : Fin (n+1) → FMatrix m r) (w₀ : FMatrix m r) (t : ℕ) :
    descent A w₀ 0 t = w₀ := by induction t with | zero => rfl | succ t ih => simp [descent,ih]

private theorem descent_small_loss (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) :
    ∃ h > (0:ℝ), Tendsto (fun t ↦ loss A 1 (descent A w₀ h t)) atTop (𝓝 0) := by
  obtain ⟨v,g,hm⟩ := maxMargin_exists hs
  let R := nuclearRadius A
  have hR : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  let h := (2*(1+R^2))⁻¹
  have hp : 0 < h := by dsimp [h]; positivity
  have small : h*R^2 ≤ 1/2 := by
    dsimp [h]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  let w := descent A w₀ h
  let c := h*g^2/2
  have hc : 0 < c := div_pos (mul_pos hp (sq_pos_of_pos hm.1)) zero_lt_two
  have step (t : ℕ) : Real.log (loss A 1 (w (t+1))) - Real.log (loss A 1 (w t)) ≤ -c := by
    let z := meanData A 1 (w t)
    have ub : ‖z‖ ≤ R := mean_upper (norm_le_nuclearRadius A) 1 _
    have lb : g ≤ ‖z‖ := mean_lower hm 1 _
    have a : 1*h*R*‖z‖ ≤ 1 := by
      rw [one_mul]
      nlinarith only [mul_le_mul_of_nonneg_left ub (mul_nonneg hp.le hR),small]
    have l := logloss_step (w t) z (norm_le_nuclearRadius A) zero_le_one hp.le a
    rw [real_inner_self_eq_norm_sq] at l
    change Real.log (loss A 1 (w t + h • z)) - _ ≤ _
    dsimp only [c]
    nlinarith only [l,mul_le_mul_of_nonneg_right small (mul_nonneg hp.le (sq_nonneg ‖z‖)),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.1.le lb 2) hp.le]
  have cum (t : ℕ) :
      Real.log (loss A 1 (w t)) ≤ Real.log (loss A 1 w₀) - t*c := by
    induction t with
    | zero => simp [w,descent]
    | succ t ih => rw [Nat.cast_succ]; nlinarith only [ih,step t]
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hc
  have dec : Tendsto (fun t : ℕ ↦ Real.log (loss A 1 (w t))) atTop atBot :=
    tendsto_atBot.2 (fun b ↦ (grow.eventually_ge_atTop (Real.log (loss A 1 w₀)-b)).mono
      (fun t ht ↦ by have ht' : Real.log (loss A 1 w₀)-b ≤ (t:ℝ)*c := ht; linarith [cum t]))
  refine ⟨h,hp,?_⟩
  simpa only [Function.comp_def,Real.exp_log (loss_pos ..)] using Real.tendsto_exp_atBot.comp dec

theorem gram_roots_finite (A : Matrix (Fin m) (Fin r) ℝ) :
    {s : ℝ | 0 < s ∧ gramTest A s = 0}.Finite := by
  let G := A.transpose*A
  apply Set.Finite.of_injOn (f := fun s : ℝ ↦ s^2)
    (t := {x : ℝ | G.charpoly.IsRoot x})
  · intro s hs
    have h : ((s^2 • (1 : Matrix (Fin r) (Fin r) ℝ)) - G).det = 0 := by
      rw [← neg_sub G, Matrix.det_neg, show (G - s^2 • 1).det = 0 from hs.2, mul_zero]
    change G.charpoly.eval (s^2) = 0
    simpa only [Matrix.eval_charpoly, Matrix.scalar_apply,Matrix.smul_one_eq_diagonal] using h
  · intro x hx y hy eq
    exact (sq_eq_sq₀ hx.1.le hy.1.le).mp eq
  · exact Polynomial.finite_setOfPred_isRoot G.charpoly_monic.ne_zero

theorem polynomialUpdate_zero (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (ε : ℝ) (w : FMatrix m r) :
    polynomialUpdate p A ε 0 w = gradientScale A ε w • meanData A 1 w := by
  let a := gradientScale A ε w
  let z := meanData A 1 w
  change (∑ j, (a * ‖rightPart z j‖ / ‖rightPart z j‖) • rightPart z j) = a • z
  conv_rhs => rw [← (matrixComponents m r).reconstruct z, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = a • rightPart z j
  by_cases hz : rightPart z j = 0
  · simp [hz]
  · rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]

theorem normalized_gradient_tendsto {ι : Type*} {l : Filter ι} (A : Fin (n+1) → FMatrix m r)
    {ε : ℝ} (hε : 0 < ε) {w : ι → FMatrix m r} (dec : Tendsto (fun t ↦ loss A 1 (w t)) l (𝓝 0)) :
    Tendsto (fun t ↦ gradientScale A ε (w t) • rowMatrix (meanData A 1 (w t))) l (𝓝 0) := by
  let R := nuclearRadius A
  have normBound (t : ι) : ‖gradientScale A ε (w t) • meanData A 1 (w t)‖ ≤
      loss A 1 (w t) / ε * R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (gradientScale_pos A hε _)]
    apply mul_le_mul _ (mean_upper (norm_le_nuclearRadius A) 1 _) (norm_nonneg _)
      (div_nonneg (loss_pos ..).le hε.le)
    exact div_le_div_of_nonneg_left (loss_pos A 1 (w t)).le hε
      (le_add_of_nonneg_right (mul_nonneg (loss_pos A 1 (w t)).le (norm_nonneg _)))
  have wz : Tendsto (fun t ↦ gradientScale A ε (w t) • meanData A 1 (w t)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) normBound (by simpa using (dec.div_const ε).mul_const R)
  apply tendsto_pi_nhds.mpr; intro i
  apply tendsto_pi_nhds.mpr; intro j
  exact ((EuclideanSpace.proj j (𝕜:=ℝ)).continuous.tendsto _).comp
      (((PiLp.proj _ _ i : FMatrix m r →L[ℝ] EuclideanSpace ℝ (Fin r)).continuous.tendsto _).comp wz)

/-- A finite prefix of positive steps of the actual matrix recurrence takes an
arbitrary initial parameter to one whose full Gram spectrum avoids the null set. -/
theorem exists_regular_prefix (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (p : ℝ → ℝ) (w₀ : FMatrix m r)
    {ε : ℝ} (hε : 0 < ε) {E : Set ℝ} (null : volume E = 0) (pos : ∀ s ∈ E, 0 < s) :
    ∃ N : ℕ, ∃ η : ℕ → ℝ, (∀ t, 0 < η t) ∧
      RegularGradient A ε E (polynomialRun p A w₀ ε (fun _ ↦ 0) η N) := by
  obtain ⟨h,hp,dec⟩ := descent_small_loss A hs w₀
  let B (v : FMatrix m r) := gradientScale A ε v • rowMatrix (meanData A 1 v)
  let w := descent A w₀ h
  have tendB : Tendsto (fun t ↦ B (w t)) atTop (𝓝 0) := normalized_gradient_tendsto A hε dec
  let S := {s : ℝ | 0 < s ∧ gramTest (B w₀) s = 0}
  have excludes (s : ℝ) (hs : s ∈ S) : ∀ᶠ N in atTop, gramTest (B (w N)) s ≠ 0 := by
    have hc : Continuous (fun U : Matrix (Fin m) (Fin r) ℝ ↦ gramTest U s) := by unfold gramTest; fun_prop
    have h0 : gramTest (0 : Matrix (Fin m) (Fin r) ℝ) s ≠ 0 := by
      simp [gramTest,Matrix.det_neg,hs.1.ne']
    exact (hc.continuousAt.tendsto.comp tendB).eventually_ne h0
  obtain ⟨N,hN⟩ := ((gram_roots_finite (B w₀)).eventually_all.mpr excludes).exists
  let F (x : ℝ × ℝ) := gramTest (B (descent A w₀ x.1 N)) x.2
  have analytic (x) : AnalyticAt ℝ F x := gramTest_analyticAt (fun i j t ↦
    analytic_gradient_entry A hs hε (descent_analytic A w₀ N t) i j) x
  have witness (s) (hmem : s ∈ E) : ∃ t, F (t,s) ≠ 0 := by
    by_cases root : gramTest (B w₀) s = 0
    · exact ⟨h,hN s ⟨pos s hmem,root⟩⟩
    · exact ⟨0,by simpa [F,descent_zero] using root⟩
  have aeGood : ∀ᵐ (t : ℝ) ∂volume, RegularGradient A ε E (descent A w₀ t N) := by
    rw [ae_iff]
    simpa only [RegularGradient, not_forall, not_not, exists_prop] using analytic_null_levels F analytic null witness
  have nonempty : volume (Ioo (0:ℝ) 1) ≠ 0 := by simp
  obtain ⟨v,hv,good⟩ := ((frequently_ae_mem_iff.mpr nonempty).and_eventually aeGood).exists
  let η (t : ℕ) := v / gradientScale A ε (descent A w₀ v t)
  have run (t : ℕ) : polynomialRun p A w₀ ε (fun _ ↦ 0) η t = descent A w₀ v t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [polynomialRun,ih,polynomialUpdate_zero,smul_smul,div_mul_cancel₀ _ (gradientScale_pos A hε _).ne']
      rfl
  exact ⟨N,η,fun t ↦ div_pos hv.1 (gradientScale_pos A hε _),run N ▸ good⟩

end MuonMargin
