module

public import MuonMargin.StageClock
public import MuonMargin.MeanError
import Mathlib.Tactic.Linarith

/-! # Pathwise estimates between consecutive stage endpoints -/

@[expose] public section
open Filter Set
open scoped Topology
namespace MuonMargin

variable {m r n : ℕ}

theorem logLoss_move (A : Fin (n+1) → FMatrix m r) (w v : FMatrix m r) :
    Real.log (loss A 1 v)-Real.log (loss A 1 w) ≤ nuclearRadius A * ‖v-w‖ := by
  let c := nuclearRadius A * ‖v-w‖
  have bd (i) : -inner ℝ (A i) (v-w) ≤ c :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (norm_le_nuclearRadius A i) (norm_nonneg _)))
  have h := loss_ratio A 1 1 w (v-w)
  have eq : w+(1:ℝ) • (v-w)=v := by simp
  rw [eq] at h
  have upper : loss A 1 v / loss A 1 w ≤ Real.exp c := calc
    _ = ∑ i, weight A 1 w i * Real.exp (-inner ℝ (A i) (v-w)) := by simpa using h
    _ ≤ ∑ i, weight A 1 w i * Real.exp c := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (bd i)) (weight_nonneg ..))
    _ = _ := by rw [← Finset.sum_mul,sum_weights,one_mul]
  rw [← Real.log_div (loss_pos ..).ne' (loss_pos ..).ne']
  exact (Real.log_le_log (div_pos (loss_pos ..) (loss_pos ..)) upper).trans_eq (Real.log_exp c)

theorem run_distance (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) {ε M : ℝ}
    (hε : 0 < ε) (hM : 1 ≤ M) (maps : MapsTo p (Icc 0 M) (Icc 0 M))
    (w : FMatrix m r) (K : ℕ → ℕ) (η : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j) (t : ℕ) :
    ‖polynomialRun p A w ε K η t-w‖ ≤ (Real.sqrt r*M)*elapsed η t := by
  induction t with
  | zero => simp [polynomialRun,elapsed]
  | succ t ih =>
    let W := polynomialRun p A w ε K η t
    let E := polynomialUpdate p A ε (K t) W
    have ub := (operator_frobenius E).2.trans (mul_le_mul_of_nonneg_left
      (polynomialUpdate_bound A p hε hM maps W _) (Real.sqrt_nonneg _))
    change ‖W+η t • E-w‖ ≤ _
    rw [show W+η t • E-w = (W-w)+η t • E by abel]
    have h := (norm_add_le (W-w) (η t • E)).trans (add_le_add ih
      (show ‖η t • E‖ ≤ η t*(Real.sqrt r*M) by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hη t)]; exact mul_le_mul_of_nonneg_left ub (hη t)))
    rw [elapsed_succ]
    exact h.trans_eq (by ring)

theorem bounded_growth (u e : ℕ → ℝ) (ne : ∀ j, 0 ≤ e j) (se : Summable e)
    (inc : ∀ᶠ j in atTop, u (j+1)-u j ≤ e j) : ∃ B : ℝ, ∀ j, u j ≤ B := by
  let d j := max (u (j+1)-u j) 0
  have dp j : 0 ≤ d j := le_max_right ..
  have sd : Summable d := se.of_norm_bounded_eventually_nat <| inc.mono (fun j hj ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (dp j)]; exact max_le hj (ne j))
  refine ⟨u 0+∑' j, d j,fun j ↦ ?_⟩
  have h (k) : u k ≤ u 0+∑ i ∈ Finset.range k, d i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith only [ih,show u (k+1)-u k ≤ d k from le_max_left ..]
  exact (h j).trans (add_le_add_right (sd.sum_le_tsum _ (fun i _ ↦ dp i)) _)

/-- Norm and logarithmic loss at the stage boundaries. The random argument
enters only through bounded partial sums Z and q and summability of e. -/
theorem path_endpoint_bounds (A : Fin (n+1) → FMatrix m r)
    (w v E D Z : ℕ → FMatrix m r) (q h δ e : ℕ → ℝ) (μ g C : ℝ)
    (cpos : 0 ≤ C) (hp : ∀ b, 0 ≤ h b ∧ h b ≤ 1)
    (h0 : Tendsto h atTop (𝓝 0)) (hsq : Summable (fun b ↦ (h b)^2))
    (δp : ∀ b, 0 ≤ δ b) (sδ : Summable δ) (ep : ∀ b, 0 ≤ e b) (se : Summable e)
    (near : ∀ᶠ b in atTop, ‖w (b+1)-(v b+h b • E b)‖ ≤ δ b)
    (prep : ∀ b, ‖v b-w b‖ ≤ C*δ b) (bounded : ∀ b, ‖E b‖ ≤ C)
    (mean : ∀ b, opNorm (D b) ≤ μ+e b ∧ μ*g-e b ≤ inner ℝ (meanData A 1 (v b)) (D b))
    (zs : ∀ b, Z (b+1)=Z b+h b • (E b-D b))
    (qs : ∀ b, q (b+1)=q b+h b*inner ℝ (meanData A 1 (v b)) (E b-D b))
    (zb : ∃ B : ℝ, ∀ b, ‖Z b‖ ≤ B) (qb : ∃ B : ℝ, ∀ b, |q b| ≤ B) :
    ∃ B L : ℝ, ∀ b, opNorm (w b) ≤ μ*elapsed h b+B ∧
      Real.log (loss A 1 (w b)) ≤ -μ*g*elapsed h b+L := by
  let R := nuclearRadius A
  have Rpos : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  let err b := w (b+1)-(v b+h b • E b)
  have en : ∀ᶠ b in atTop, ‖err b‖ ≤ δ b := near
  have econ (b) : h b*e b ≤ e b := mul_le_of_le_one_left (ep b) (hp b).2
  let un b := opNorm (w b-Z b)-μ*elapsed h b
  obtain ⟨B,ub⟩ := bounded_growth un (fun b ↦ (1+C)*δ b+e b)
    (fun b ↦ add_nonneg (mul_nonneg (by positivity) (δp b)) (ep b)) ((sδ.mul_left _).add se) (by
      filter_upwards [en] with b he
      have move : w (b+1)-Z (b+1) = (w b-Z b)+h b • D b+(v b-w b)+err b := by
        rw [zs]; dsimp [err]; module
      have add (x y : FMatrix m r) : opNorm (x+y) ≤ opNorm x+opNorm y := by
        unfold opNorm; rw [map_add]; exact norm_add_le _ _
      have scale : opNorm (h b • D b)=h b*opNorm (D b) := by simp [opNorm,norm_smul,abs_of_nonneg (hp b).1]
      have z := (add _ (err b)).trans (add_le_add ((add _ (v b-w b)).trans
        (add_le_add (add (w b-Z b) (h b • D b)) ((operator_frobenius _).1.trans (prep b))))
        ((operator_frobenius _).1.trans he))
      rw [← move,scale] at z
      have m := mul_le_mul_of_nonneg_left (mean b).1 (hp b).1
      simp only [un,elapsed_succ]
      linarith only [z,m,econ b])
  let ul b := Real.log (loss A 1 (w b))+μ*g*elapsed h b+q b
  have tiny : ∀ᶠ b in atTop, h b*R*C ≤ 1 := by
    have lim : Tendsto (fun b ↦ h b*R*C) atTop (𝓝 0) := by simpa using (h0.mul_const R).mul_const C
    exact lim.eventually_le_const zero_lt_one
  obtain ⟨L,ulb⟩ := bounded_growth ul (fun b ↦ (R*(1+C))*δ b + e b + (R*C)^2*(h b)^2)
    (fun b ↦ by positivity [δp b,ep b]) (((sδ.mul_left _).add se).add (hsq.mul_left _)) (by
      filter_upwards [en,tiny] with b he ht
      have pe := mul_le_mul_of_nonneg_left (prep b) Rpos
      have ee := mul_le_mul_of_nonneg_left he Rpos
      have mr := mul_le_mul_of_nonneg_left (bounded b) (mul_nonneg (hp b).1 Rpos)
      have sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hp b).1 Rpos) (norm_nonneg _)) mr 2
      have des := logloss_step (A:=A) (v b) (E b) (norm_le_nuclearRadius A) zero_le_one (hp b).1
        (by simpa using mr.trans ht)
      simp only [one_mul,neg_mul] at des
      have sc := mul_le_mul_of_nonneg_left (mean b).2 (hp b).1
      simp only [ul,qs,inner_sub_right,elapsed_succ]
      change Real.log (loss A 1 (w (b+1)))+μ*g*(elapsed h b+h b)+
        (q b+h b*(inner ℝ (meanData A 1 (v b)) (E b)-inner ℝ (meanData A 1 (v b)) (D b))) -
        (Real.log (loss A 1 (w b))+μ*g*elapsed h b+q b) ≤ _
      dsimp only [err,R] at ee pe mr sq sc des ⊢
      linarith only [des,sq,ee,pe,sc,econ b,logLoss_move A (w b) (v b),logLoss_move A (v b+h b • E b) (w (b+1))])
  obtain ⟨ZB,zB⟩ := zb
  obtain ⟨qB,qb'⟩ := qb
  refine ⟨B+ZB,L+qB,fun b ↦ ⟨?_,?_⟩⟩
  · have add := norm_add_le (asOperator m r (w b-Z b)) (asOperator m r (Z b))
    rw [← map_add,sub_add_cancel] at add
    change opNorm (w b) ≤ opNorm (w b-Z b)+opNorm (Z b) at add
    have bound := ub b; dsimp [un] at bound
    linarith only [add,bound,(operator_frobenius (Z b)).1,zB b]
  · have bound := ulb b; dsimp [ul] at bound
    linarith only [bound,(abs_le.mp (qb' b)).1]

end MuonMargin
