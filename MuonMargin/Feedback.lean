module

public import MuonMargin.OrbitMeans
public import MuonMargin.RecoverySchedules
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovery from finite count averages along training -/

public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin

private theorem norm_op_add_le {m r : ℕ} (x y : FMatrix m r) :
    opNorm (x+y) ≤ opNorm x + opNorm y := by
  simp only [opNorm,map_add]; exact norm_add_le _ _

private theorem norm_op_smul {m r : ℕ} (h : ℝ) (x : FMatrix m r) :
    opNorm (h • x) = |h| * opNorm x := by simp only [opNorm,map_smul,norm_smul,Real.norm_eq_abs]

private theorem op_bound_response {m r : ℕ} (z : FMatrix m r) (f : ℝ → ℝ) {M : ℝ}
    (hM : 0 < M) (hf : ∀ j : Fin r, |f ‖rightPart z j‖| ≤ M) : opNorm (spectralMap f z) ≤ M := by
  let f₁ (s : ℝ) := f s/M
  have bound := spectralMap_opNorm z f₁ (fun j ↦ by
    dsimp [f₁]; rw [abs_div,abs_of_pos hM,div_le_one hM]; exact hf j)
  have ident : spectralMap f z = M • spectralMap f₁ z := by
    unfold spectralMap
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul,← mul_div_assoc]
    dsimp only [f₁]
    rw [mul_div_cancel₀ _ hM.ne']
  rw [ident,norm_op_smul,abs_of_pos hM]
  exact mul_le_of_le_one_right hM.le bound

/-- Once the current averaged directions have a summable error, the two accumulated
discrepancies suffice for both rates as the gradient changes along training. -/
theorem rates_of_feedback {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (w E D Z : ℕ → FMatrix m r) (q η : ℕ → ℝ) {μ g M : ℝ}
    (hμ : 0 < μ) (hg : 0 < g) (ho : SpectralOptimum A g) (hM : 0 ≤ M)
    (hη : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hin : Tendsto (elapsed η) atTop atTop)
    (hsq : Summable (fun t ↦ (η t)^2))
    (hsmall : ∀ t, η t * nuclearRadius A * (Real.sqrt r*M) ≤ 1)
    (bound : ∀ t, opNorm (E t) ≤ M)
    (mean : ∀ t, opNorm (D t) ≤ μ+η t ∧
      μ*g-η t ≤ inner ℝ (meanData A 1 (w t)) (D t))
    (wstep : ∀ t, w (t+1) = w t + η t • E t)
    (hZ : Z 0 = 0) (hq : q 0 = 0)
    (zstep : ∀ t, Z (t+1) = Z t + η t • (E t-D t))
    (qstep : ∀ t, q (t+1) = q t + η t*inner ℝ (meanData A 1 (w t)) (E t-D t))
    (choice : ∀ t, inner ℝ (Z t) (E t-D t) + q t*inner ℝ (meanData A 1 (w t)) (E t-D t) ≤ 0) :
    RecoveryRate A w η μ g := by
  let R := nuclearRadius A
  let J := Real.sqrt r * M
  let V := Real.sqrt r*(M+μ+1)
  let B := V^2+(R*V)^2
  let C := ∑' t, (η t)^2
  let v t := E t-D t
  let z t := meanData A 1 (w t)
  let c t := inner ℝ (z t) (v t)
  have hR : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  have hJ : 0 ≤ J := mul_nonneg (Real.sqrt_nonneg _) hM
  have hV : 0 ≤ V := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have eF (t : ℕ) : ‖E t‖ ≤ J :=
    (operator_frobenius _).2.trans (mul_le_mul_of_nonneg_left (bound t) (Real.sqrt_nonneg _))
  have vF (t : ℕ) : ‖v t‖ ≤ V := by
    have dF := (operator_frobenius (D t)).2.trans
      (mul_le_mul_of_nonneg_left ((mean t).1.trans (add_le_add_right (hη t).2 μ)) (Real.sqrt_nonneg _))
    calc ‖v t‖ ≤ ‖E t‖ + ‖D t‖ := norm_sub_le _ _
         _ ≤ J + Real.sqrt r*(μ+1) := add_le_add (eF t) dF
         _ = V := by dsimp [J,V]; ring
  have hh (t : ℕ) : ‖v t‖^2+(c t)^2 ≤ B := by
    have hc : |c t| ≤ R*V := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (mean_upper (norm_le_nuclearRadius A) 1 (w t)) (vF t) (norm_nonneg _) hR)
    apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) (vF t) 2)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have budget (t : ℕ) : ∑ i ∈ Finset.range t, (η i)^2 ≤ C :=
    hsq.sum_le_tsum _ (fun i _ ↦ sq_nonneg _)
  have cap := feedback_energy hZ hq (fun t ↦ (hη t).1) zstep qstep choice hh hB budget
  have rz (t : ℕ) : ‖Z t‖ ≤ B*C+1 := by
    nlinarith only [cap t, sq_nonneg (q t), sq_nonneg (‖Z t‖-1)]
  have rq (t : ℕ) : -(B*C+1) ≤ q t := by
    nlinarith only [cap t, sq_nonneg ‖Z t‖, sq_nonneg (q t+1)]
  have nw (t : ℕ) : opNorm (w t-Z t) ≤ opNorm (w 0) + μ*elapsed η t +
      ∑ i ∈ Finset.range t, (η i)^2 := by
    induction t with
    | zero => simp [hZ,elapsed]
    | succ t ih =>
      have ident : w (t+1)-Z (t+1) = w t-Z t + η t • D t := by
        rw [wstep,zstep,smul_sub]; abel
      rw [ident,elapsed_succ,Finset.sum_range_succ]
      have op := norm_op_add_le (w t-Z t) (η t • D t)
      rw [norm_op_smul,abs_of_nonneg (hη t).1] at op
      nlinarith only [op,ih,mul_le_mul_of_nonneg_left (mean t).1 (hη t).1]
  let logL t := Real.log (loss A 1 (w t))
  have ll (t : ℕ) : logL t + q t + μ*g*elapsed η t ≤
      logL 0 + (1+(R*J)^2)*∑ i ∈ Finset.range t, (η i)^2 := by
    induction t with
    | zero => simp [hq,elapsed]
    | succ t ih =>
      have hb := mul_le_mul_of_nonneg_left (eF t) (mul_nonneg (hη t).1 hR)
      have sm := hb.trans (hsmall t)
      have step := logloss_step (A:=A) (w t) (E t) (norm_le_nuclearRadius A) zero_le_one
        (hη t).1 (by simpa using sm)
      simp only [one_mul,neg_mul,← wstep] at step
      change logL (t+1)-logL t ≤ _ at step
      rw [qstep,inner_sub_right,elapsed_succ,Finset.sum_range_succ]
      have hs := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hη t).1 hR) (norm_nonneg _)) hb 2
      nlinarith only [ih,step,hs,mul_le_mul_of_nonneg_left (mean t).2 (hη t).1]
  apply recovery_of_log_norm hg hμ ho hin
    (B := logL 0+(1+(R*J)^2)*C+(B*C+1)) (D := opNorm (w 0)+C+(B*C+1))
  apply Eventually.of_forall
  intro t
  have lossBudget := (ll t).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (budget t) (by positivity : 0 ≤ 1+(R*J)^2)) _)
  have wBudget := (nw t).trans (add_le_add_right (budget t) _)
  have fin := norm_op_add_le (w t-Z t) (Z t)
  rw [sub_add_cancel] at fin
  constructor
  · change _ ≤ -logL t
    linarith [rq t]
  · linarith [(operator_frobenius (Z t)).1,rz t]

private theorem feedback_sequence {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (p : ℝ → ℝ) (w₀ : FMatrix m r) (ε : ℝ) (η : ℕ → ℝ) {μ g M : ℝ}
    (hμ : 0 < μ) (hg : 0 < g) (ho : SpectralOptimum A g) (hM : 0 ≤ M)
    (hη : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hin : Tendsto (elapsed η) atTop atTop)
    (hsq : Summable (fun t ↦ (η t)^2))
    (hsmall : ∀ t, η t * nuclearRadius A * (Real.sqrt r*M) ≤ 1)
    (bound : ∀ w i, opNorm (polynomialUpdate p A ε i w) ≤ M)
    (ready : ∀ (t : ℕ) w, ∃ I : Finset ℕ, I.Nonempty ∧ (∀ i ∈ I, t ≤ i) ∧
      let D := (I.card : ℝ)⁻¹ • ∑ i ∈ I, polynomialUpdate p A ε i w
      opNorm D ≤ μ+η t ∧ μ*g-η t ≤ inner ℝ (meanData A 1 w) D) :
    ∃ K : ℕ → ℕ, (∀ t, t ≤ K t) ∧
      RecoveryRate A (polynomialRun p A w₀ ε K η) η μ g := by
  classical
  let I t w := (ready t w).choose
  let avg t (w : FMatrix m r) := ((I t w).card : ℝ)⁻¹ • ∑ i ∈ I t w, polynomialUpdate p A ε i w
  let E w i := polynomialUpdate p A ε i w
  let score w d := inner ℝ (meanData A 1 w) d
  let pick (t : ℕ) (w Z : FMatrix m r) (q : ℝ) := exists_balanced_count
    ((ready t w).choose_spec.1) (E w) Z (meanData A 1 w) q
  let index (t : ℕ) (w Z : FMatrix m r) (q : ℝ) := (pick t w Z q).choose
  let step (t : ℕ) (x : FMatrix m r × FMatrix m r × ℝ) :=
    let out := E x.1 (index t x.1 x.2.1 x.2.2)
    let v := out-avg t x.1
    (x.1+η t • out, x.2.1+η t • v, x.2.2+η t*score x.1 v)
  let x : ℕ → FMatrix m r × FMatrix m r × ℝ := Nat.rec (w₀,0,0) step
  let K t := index t (x t).1 (x t).2.1 (x t).2.2
  have chose (t) := (pick t (x t).1 (x t).2.1 (x t).2.2).choose_spec
  have eqW (t : ℕ) : polynomialRun p A w₀ ε K η t = (x t).1 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [polynomialRun,ih]
  refine ⟨K,fun t ↦ (ready t (x t).1).choose_spec.2.1 _ (chose t).1,?_⟩
  rw [show polynomialRun p A w₀ ε K η = fun t ↦ (x t).1 from funext eqW]
  exact rates_of_feedback A (fun t ↦ (x t).1) (fun t ↦ E (x t).1 (K t))
    (fun t ↦ avg t (x t).1) (fun t ↦ (x t).2.1) (fun t ↦ (x t).2.2) η
    hμ hg ho hM hη hin hsq hsmall (fun t ↦ bound _ _) (fun t ↦ (ready t _).choose_spec.2.2)
    (fun _ ↦ rfl) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun t ↦ (chose t).2)

theorem scalar_input {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) {ε : ℝ} (hε : 0 < ε) :
    let L := loss A 1 w
    let z := meanData A 1 w
    let a := L/(ε+L*‖z‖)
    0 < a ∧ ∀ j : Fin r, a*‖rightPart z j‖ < 1 := by
  intro L z a
  have hL : 0 < L := loss_pos _ _ _
  have hden : 0 < ε + L*‖z‖ := add_pos_of_pos_of_nonneg hε (mul_nonneg hL.le (norm_nonneg _))
  have ha : 0 < a := div_pos hL hden
  refine ⟨ha,fun j ↦ ?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (part_le (matrixComponents m r) z j) ha.le)
  change L/(ε+L*‖z‖)*‖z‖ < 1
  rw [div_mul_eq_mul_div,div_lt_one hden]
  linarith

theorem ready_at_regular_inputs {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) (w : FMatrix m r) {ε g μ δ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (ho : SpectralOptimum A g)
    (good : ∀ j : Fin r, ‖rightPart (meanData A 1 w) j‖ ≠ 0 → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i]
        (loss A 1 w / (ε + loss A 1 w * ‖meanData A 1 w‖) * ‖rightPart (meanData A 1 w) j‖))
        atTop (𝓝 μ)) (t : ℕ) :
    ∃ k ≥ t, let D := ((I k).card : ℝ)⁻¹ • ∑ i ∈ I k, polynomialUpdate p A ε i w
             opNorm D ≤ μ+δ ∧ μ*g-δ ≤ inner ℝ (meanData A 1 w) D := by
  let L := loss A 1 w
  let z := meanData A 1 w
  let a := L/(ε+L*‖z‖)
  have hm := orbit_average_polar z p I (a:=a) (μ:=μ) good
  have hp : opNorm (compactPolar z) ≤ 1 := spectralMap_opNorm _ _ (fun _ ↦ by norm_num)
  have hn : opNorm (μ • compactPolar z) ≤ μ := by
    rw [norm_op_smul,abs_of_pos hμ]; exact mul_le_of_le_one_right hμ.le hp
  obtain ⟨v,hv,hv'⟩ := ho.1
  have hg' : g ≤ inner ℝ z v := calc
    g = ∑ i, weight A 1 w i*g := by rw [← Finset.sum_mul, sum_weights, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hv' i) (weight_nonneg ..))
    _ = _ := by simp [z,meanData,sum_inner,real_inner_smul_left]
  have hs : g ≤ ∑ j, ‖rightPart z j‖ := hg'.trans ((support_singular_sum _ _).trans
    (mul_le_of_le_one_right (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) hv))
  have hscore : μ*g ≤ inner ℝ z (μ • compactPolar z) := by
    rw [real_inner_smul_right,compactPolar,spectralMap_score]
    simpa using mul_le_mul_of_nonneg_left hs hμ.le
  have nlim := ((continuous_norm.comp (asOperator m r).continuous_of_finiteDimensional).continuousAt.tendsto).comp hm
  have sc : Continuous (fun u : FMatrix m r ↦ inner ℝ z u) := continuous_const.inner continuous_id
  have slim := sc.continuousAt.tendsto.comp hm
  have normEvent := nlim.eventually_lt_const (show opNorm (μ • compactPolar z) < μ+δ by linarith)
  have scoreEvent := slim.eventually_const_lt (show μ*g-δ < inner ℝ z (μ • compactPolar z) by linarith)
  obtain ⟨k,hk,h₁,h₂⟩ := ((eventually_ge_atTop t).and (normEvent.and scoreEvent)).exists
  exact ⟨k,hk,h₁.le,h₂.le⟩

/-- An invariant interval bounds the operator norm of each actual polynomial update. -/
theorem polynomialUpdate_bound {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (p : ℝ → ℝ) {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M)
    (hm : Set.MapsTo p (Set.Icc 0 M) (Set.Icc 0 M)) (w : FMatrix m r) (i : ℕ) :
    opNorm (polynomialUpdate p A ε i w) ≤ M := by
  let z := meanData A 1 w
  let a := loss A 1 w/(ε+loss A 1 w*‖z‖)
  change opNorm (spectralMap (fun s ↦ p^[i] (a*s)) z) ≤ M
  apply op_bound_response _ _ (zero_lt_one.trans_le hM)
  intro j
  have inp := scalar_input A w hε
  have hpi := hm.iterate i (show a*‖rightPart z j‖ ∈ Set.Icc (0:ℝ) M from
    ⟨mul_nonneg inp.1.le (norm_nonneg _),(inp.2 j).le.trans hM⟩)
  simpa only [abs_of_nonneg hpi.1] using hpi.2

/-- If scalar count averages converge at every positive input, the feedback rule needs
no preliminary motion. The selected counts are applied to the evolving matrix gradient. -/
theorem feedback_recovery_everywhere {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M)
    (hm : Set.MapsTo p (Set.Icc 0 M) (Set.Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ s ∈ Set.Ioo (0:ℝ) 1, Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)) :
    ∃ h > (0:ℝ), ∃ g > (0:ℝ), SpectralOptimum A g ∧ ∃ K : ℕ → ℕ,
      (∀ t, t ≤ K t) ∧ RecoveryRate A (polynomialRun p A w₀ ε K (harmonicStep h))
        (harmonicStep h) μ g := by
  obtain ⟨g,hg,ho⟩ := spectralOptimum_exists hs
  let B := nuclearRadius A * (Real.sqrt r*M)
  let h := (1+B)⁻¹
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hB : 0 ≤ B := mul_nonneg ((norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0))
    (mul_nonneg (Real.sqrt_nonneg _) hM₀)
  have dpos : 0 < 1+B := by linarith
  have hh : 0 < h := inv_pos.mpr dpos
  have hh₁ : h ≤ 1 := by dsimp only [h]; rw [inv_le_one₀ dpos]; linarith
  have hη (t : ℕ) : 0 < harmonicStep h t ∧ harmonicStep h t ≤ h := by
    refine ⟨div_pos hh (by positivity),?_⟩
    apply div_le_self hh.le (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  refine ⟨h,hh,g,hg,ho,feedback_sequence A p w₀ ε (harmonicStep h) hμ hg ho hM₀
    (fun t ↦ ⟨(hη t).1.le,(hη t).2.trans hh₁⟩) (harmonic_tendsto hh) (harmonic_squares h) ?_ ?_ ?_⟩
  · intro t
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right (hη t).2 hB).trans
    change (1+B)⁻¹*B ≤ 1
    rw [inv_mul_eq_div,div_le_one dpos]; linarith
  · exact polynomialUpdate_bound A p hε hM hm
  · intro t w
    have inp := scalar_input A w hε
    obtain ⟨k,hk,hr⟩ := ready_at_regular_inputs A p I w (ε:=ε) hμ (hη t).1 ho
      (fun j hj ↦ good _ ⟨mul_pos inp.1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj)), inp.2 j⟩) t
    exact ⟨I k, hn k, fun i hmem ↦ hk.trans (hi _ _ hmem),hr⟩

end MuonMargin
