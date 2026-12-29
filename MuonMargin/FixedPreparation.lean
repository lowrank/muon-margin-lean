module

public import MuonMargin.MatrixPolynomial
public import MuonMargin.StartRegular
import Mathlib.Topology.Algebra.Polynomial

/-! # Preparation with a prescribed count and a common outer step -/

@[expose] public section
open Set Filter MeasureTheory Polynomial
open scoped Topology
namespace MuonMargin

/-- The whole preliminary block consists of actual updates with the same count
and the same outer step. -/
noncomputable def fixedPreparation {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (ε : ℝ) (J : ℕ) (w : FMatrix m r) (h : ℝ) (N : ℕ) :=
  polynomialRun p A w ε (fun _ ↦ J) (fun _ ↦ h) N

private theorem positive_profile (Q : ℝ[X]) {M : ℝ} (hM : 1 ≤ M)
    (hq : 0 < Q.eval 0) (hp : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Ioc 0 M) (Ioc 0 M))
    (J : ℕ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      c*s ≤ (fun u : ℝ ↦ u*Q.eval (u^2))^[J] s ∧
      (fun u : ℝ ↦ u*Q.eval (u^2))^[J] s ≤ C*s := by
  let P := responsePolynomial Q J
  let f (s : ℝ) := P.eval (s^2)
  have zero (j : ℕ) : (responsePolynomial Q j).eval 0 = (Q.eval 0)^j := by
    induction j with | zero => simp [responsePolynomial] | succ j ih => simp [responsePolynomial,eval_comp,ih,pow_succ]
  have pos (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < f s := by
    rcases eq_or_lt_of_le hs.1 with eq | pos
    · rw [← eq]; simpa [f,P,zero] using pow_pos hq J
    have hj := ((hp.iterate J) (show s ∈ Ioc (0:ℝ) M from ⟨pos,hs.2.trans hM⟩)).1
    rw [responsePolynomial_eval] at hj
    exact pos_of_mul_pos_right hj pos.le
  have cont : Continuous f := P.continuous.comp (continuous_id.pow 2)
  obtain ⟨a,ha,lower⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) cont.continuousOn
  obtain ⟨b,hb,upper⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) cont.continuousOn
  refine ⟨f a,pos a ha,f b,pos b hb,fun s hs ↦ ?_⟩
  rw [responsePolynomial_eval,mul_comm s]
  exact ⟨mul_le_mul_of_nonneg_right (lower hs) hs.1,mul_le_mul_of_nonneg_right (upper hs) hs.1⟩

private theorem direction_bounds {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε) (J : ℕ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (profile : ∀ s ∈ Icc (0:ℝ) 1, c*s ≤ p^[J] s ∧ p^[J] s ≤ C*s) :
    ∃ b > (0:ℝ), ∃ B > (0:ℝ), ∃ D > (0:ℝ), ∀ w,
      let a := gradientScale A ε w
      let u := polynomialUpdate p A ε J w
      a ≤ D ∧ ‖u‖ ≤ a*B ∧ b*a ≤ inner ℝ (meanData A 1 w) u := by
  obtain ⟨v,g,sep⟩ := maxMargin_exists hs
  let R := nuclearRadius A
  have hR : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  refine ⟨c*g^2, mul_pos hc (sq_pos_of_pos sep.1), C*r*R+1,by positivity,g⁻¹,inv_pos.mpr sep.1,?_⟩
  intro w
  let z := meanData A 1 w
  let a := gradientScale A ε w
  let u := polynomialUpdate p A ε J w
  let s (j : Fin r) := ‖rightPart z j‖
  have ha : 0 < a := gradientScale_pos A hε w
  have range (j : Fin r) : a*s j ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.le (norm_nonneg _),((scalar_input A w hε).2 j).le⟩
  have scale : a*g ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (mean_lower sep 1 w) ha.le).trans
    change loss A 1 w / (ε + loss A 1 w * ‖z‖) * ‖z‖ ≤ 1
    rw [div_mul_eq_mul_div,div_le_one (add_pos_of_pos_of_nonneg hε (mul_nonneg (loss_pos ..).le (norm_nonneg _)))]
    linarith
  refine ⟨(show a ≤ g⁻¹ by rw [← one_div,le_div_iff₀ sep.1]; exact scale),?_,?_⟩
  · change ‖∑ j, (p^[J] (a*s j)/s j) • rightPart z j‖ ≤ a*_
    apply (norm_sum_le _ _).trans
    have each (j : Fin r) : ‖(p^[J] (a*s j)/s j) • rightPart z j‖ ≤ a*(C*R) := by
      have low := (profile _ (range j)).1
      have up := (profile _ (range j)).2
      have pos := (mul_nonneg hc.le (range j).1).trans low
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg pos (norm_nonneg _))]
      change p^[J] (a*s j)/s j*s j ≤ _
      by_cases eq : s j = 0
      · simp [eq,mul_nonneg ha.le (mul_nonneg hC.le hR)]
      · rw [div_mul_cancel₀ _ eq]
        have upper : s j ≤ R := (part_le (matrixComponents m r) z j).trans (mean_upper (norm_le_nuclearRadius A) 1 w)
        nlinarith only [up,mul_le_mul_of_nonneg_left upper (mul_nonneg hC.le ha.le)]
    apply (Finset.sum_le_sum (fun j _ ↦ each j)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith only [ha.le]
  · change _ ≤ inner ℝ z (spectralMap (fun s ↦ p^[J] (a*s)) z)
    rw [spectralMap_score]
    have sqsum : ∑ j, (s j)^2 = ‖z‖^2 := by
      calc _ = ∑ j, inner ℝ z ((matrixComponents m r).part z j) := Finset.sum_congr rfl (fun j _ ↦ (inner_part ..).symm)
           _ = ‖z‖^2 := by rw [← inner_sum,(matrixComponents m r).reconstruct,real_inner_self_eq_norm_sq]
    calc c*g^2*a ≤ (c*a)*‖z‖^2 := by
           nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sep.1.le (mean_lower sep 1 w) 2) (mul_nonneg hc.le ha.le)]
         _ = ∑ j, (c*(a*s j))*s j := by rw [← sqsum,Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ ↦ by ring)
         _ ≤ _ := Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (profile _ (range j)).1 (norm_nonneg _))

/-- A fixed, sufficiently small step drives the loss to zero for one prescribed
inner count. The step may depend on the sample and is a witness for analyticity. -/
theorem fixedPreparation_small_loss {m r n : ℕ} (Q : ℝ[X]) (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M)
    (hq : 0 < Q.eval 0) (hp : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Ioc 0 M) (Ioc 0 M))
    (J : ℕ) (w₀ : FMatrix m r) :
    ∃ h > (0:ℝ), Tendsto (fun t ↦ loss A 1 (fixedPreparation (fun s ↦ s*Q.eval (s^2)) A ε J w₀ h t))
      atTop (𝓝 0) := by
  let p (s : ℝ) := s * Q.eval (s^2)
  obtain ⟨c,hc,C,hC,profile⟩ := positive_profile Q hM hq hp J
  obtain ⟨b,hb,B,hB,D,hD,ctrl⟩ := direction_bounds p A hs hε J hc hC profile
  let R := nuclearRadius A
  have hR : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  let V := R*B
  have hv : 0 ≤ V := mul_nonneg hR hB.le
  let h := min (1/(1+V*D)) (b/(2*(1+V^2*D)))
  have hh : 0 < h := lt_min (by dsimp [V]; positivity) (by positivity)
  have small₁ : h*(V*D) ≤ 1 := by
    have le := (le_div_iff₀ (by positivity : 0 < 1+V*D)).mp (min_le_left _ _ : h ≤ _)
    nlinarith only [le,hh.le]
  have small₂ : h*V^2*D ≤ b/2 := by
    have le := (le_div_iff₀ (by positivity : 0 < 2*(1+V^2*D))).mp (min_le_right _ _ : h ≤ _)
    nlinarith only [le,hh.le]
  let w := fixedPreparation p A ε J w₀ h
  let L (t : ℕ) := loss A 1 (w t)
  let a (t : ℕ) := gradientScale A ε (w t)
  have descent (t : ℕ) : Real.log (L (t+1)) - Real.log (L t) ≤ -(h*b/2)*a t := by
    let u := polynomialUpdate p A ε J (w t)
    obtain ⟨ad,norm,score⟩ := ctrl (w t)
    have ap : 0 < a t := gradientScale_pos A hε _
    have stepBound : h*R*‖u‖ ≤ h*V*a t := by
      nlinarith only [mul_le_mul_of_nonneg_left norm (mul_nonneg hh.le hR)]
    have sm := stepBound.trans (le_trans (mul_le_mul_of_nonneg_left ad (mul_nonneg hh.le hv))
      (by linarith only [small₁] : h*V*D ≤ 1))
    have logstep := logloss_step (w t) u (norm_le_nuclearRadius A) zero_le_one hh.le (by simpa using sm)
    have err := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hh.le hR) (norm_nonneg _)) stepBound 2
    have cap := (mul_le_mul_of_nonneg_left ad (mul_nonneg hh.le (sq_nonneg V))).trans small₂
    change Real.log (L (t+1))-Real.log (L t) ≤ _ at logstep
    nlinarith only [logstep,err,mul_le_mul_of_nonneg_left cap (mul_nonneg hh.le ap.le),
      mul_le_mul_of_nonneg_left score hh.le]
  have mono : Antitone L := antitone_nat_of_succ_le (fun t ↦ by
    apply (Real.log_le_log_iff (loss_pos ..) (loss_pos ..)).mp
    have nz : 0 ≤ (h*b/2)*a t := mul_nonneg (by positivity) (gradientScale_pos A hε (w t)).le
    change Real.log (L (t+1)) ≤ Real.log (L t)
    linarith only [descent t,nz])
  refine ⟨h,hh,(tendsto_order.mpr ⟨fun y hy ↦ Eventually.of_forall (fun t ↦ hy.trans (loss_pos ..)),?_⟩)⟩
  intro δ hδ
  by_contra! bad
  have lb (t : ℕ) : δ ≤ L t := by
    by_contra! lt
    exact bad ((eventually_ge_atTop t).mono (fun u hut ↦ not_le.mpr ((mono hut).trans_lt lt)))
  let d := ε+L 0*R
  have dp : 0 < d := add_pos_of_pos_of_nonneg hε (mul_nonneg (loss_pos ..).le hR)
  let κ := h*b/2*(δ/d)
  have kp : 0 < κ := mul_pos (div_pos (mul_pos hh hb) zero_lt_two) (div_pos hδ dp)
  have al (t : ℕ) : δ/d ≤ a t := by
    have den : 0 < ε+L t*‖meanData A 1 (w t)‖ := add_pos_of_pos_of_nonneg hε (mul_nonneg (loss_pos ..).le (norm_nonneg _))
    change δ/d ≤ L t / (ε+L t*‖meanData A 1 (w t)‖)
    apply div_le_div₀ (loss_pos A 1 (w t)).le (lb t) den
    exact add_le_add_right (mul_le_mul (mono (Nat.zero_le t)) (mean_upper (norm_le_nuclearRadius A) 1 _) (norm_nonneg _) (loss_pos ..).le) ε
  have sum (t : ℕ) : Real.log (L t) ≤ Real.log (L 0)-t*κ := by
    induction t with
    | zero => simp
    | succ t ih =>
      have dx := mul_le_mul_of_nonneg_left (al t) (by positivity : 0 ≤ h*b/2)
      change κ ≤ h*b/2*a t at dx
      rw [Nat.cast_succ]
      nlinarith only [ih,descent t,dx]
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const kp
  obtain ⟨t,ht⟩ := (grow.eventually_gt_atTop (Real.log (L 0)-Real.log δ)).exists
  have last : (Real.log (L 0)-Real.log δ) < (t:ℝ)*κ := ht
  linarith only [sum t,last, Real.log_le_log hδ (lb t)]

private theorem analytic_fixedPreparation {m r n : ℕ} (Q : ℝ[X]) (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε) (J : ℕ) (w₀ : FMatrix m r)
    {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) (N : ℕ) :
    AnalyticAt ℝ (fun u ↦ fixedPreparation (fun s ↦ s*Q.eval (s^2)) A ε J w₀ (f u) N) t := by
  induction N with
  | zero => exact analyticAt_const
  | succ N ih => exact ih.add (hf.smul (analyticAt_of_entries (analytic_update_entry Q A hs hε ih J)))

/-- With a sufficiently long but finite preliminary block, almost every total
duration works. All counts in the block are the prescribed J. The assertion is
pointwise in the initial state and holds for every sufficiently large block length. -/
theorem fixedPreparation_regular {m r n : ℕ} (Q : ℝ[X]) (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M)
    (hq : 0 < Q.eval 0) (hp : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Ioc 0 M) (Ioc 0 M))
    (J : ℕ) (w₀ : FMatrix m r) {E : Set ℝ} (null : volume E = 0) (pos : ∀ s ∈ E, 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ᵐ (u : ℝ) ∂volume, RegularGradient A ε E
      (fixedPreparation (fun s ↦ s*Q.eval (s^2)) A ε J w₀ (u/(N+1:ℕ)) (N+1)) := by
  let p (s : ℝ) := s*Q.eval (s^2)
  let B (v : FMatrix m r) := gradientScale A ε v • rowMatrix (meanData A 1 v)
  obtain ⟨h,_,dec⟩ := fixedPreparation_small_loss Q A hs hε hM hq hp J w₀
  let w := fixedPreparation p A ε J w₀ h
  have bz : Tendsto (fun N ↦ B (w N)) atTop (𝓝 0) := normalized_gradient_tendsto A hε dec
  let S := {s : ℝ | 0 < s ∧ gramTest (B w₀) s = 0}
  have avoids (s : ℝ) (hs : s ∈ S) : ∀ᶠ N in atTop, gramTest (B (w (N+1))) s ≠ 0 := by
    have zero : gramTest (0 : Matrix (Fin m) (Fin r) ℝ) s ≠ 0 := by simp [gramTest,Matrix.det_neg,hs.1.ne']
    have gc : Continuous (fun T : Matrix (Fin m) (Fin r) ℝ ↦ gramTest T s) := by unfold gramTest; fun_prop
    exact ((gc.continuousAt.tendsto.comp bz).comp (tendsto_add_atTop_nat 1)).eventually_ne zero
  filter_upwards [(gram_roots_finite (B w₀)).eventually_all.mpr avoids] with N hN
  let V (u : ℝ) := fixedPreparation p A ε J w₀ (u/(N+1:ℕ)) (N+1)
  let F (x : ℝ × ℝ) := gramTest (B (V x.1)) x.2
  have av (t : ℝ) : AnalyticAt ℝ V t := analytic_fixedPreparation Q A hs hε J w₀
    (analyticAt_id.div analyticAt_const (by positivity)) (N+1)
  have analytic (x : ℝ × ℝ) : AnalyticAt ℝ F x := gramTest_analyticAt
    (fun i j t ↦ analytic_gradient_entry A hs hε (av t) i j) x
  have init (k : ℕ) : fixedPreparation p A ε J w₀ 0 k = w₀ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change fixedPreparation p A ε J w₀ 0 k + (0:ℝ) • _ = w₀
      simp [ih]
  have witness (s : ℝ) (he : s ∈ E) : ∃ t, F (t,s) ≠ 0 := by
    by_cases root : gramTest (B w₀) s = 0
    · refine ⟨h*(N+1:ℕ),?_⟩
      change gramTest (B (fixedPreparation p A ε J w₀
        (h*((N+1:ℕ):ℝ) / ((N+1:ℕ):ℝ)) (N+1))) s ≠ 0
      rw [mul_div_cancel_right₀ _ (by positivity : ((N+1:ℕ):ℝ) ≠ 0)]
      exact hN s ⟨pos _ he,root⟩
    · exact ⟨0,by simpa [F,V,init] using root⟩
  rw [ae_iff]
  simpa only [RegularGradient,not_forall,not_not,exists_prop] using analytic_null_levels F analytic null witness

end MuonMargin
