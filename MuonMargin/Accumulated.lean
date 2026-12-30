module

public import MuonMargin.DiagonalMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The current amplification compared with its accumulated sum -/

public section
open Filter
open scoped Topology

namespace MuonMargin

/-- A bound on the relative amplification confines the true normalized input
on the one-example trajectory, even when consecutive counts have large jumps. -/
theorem accumulated_input {K : ℕ → ℕ} {η : ℕ → ℝ} {α ε H : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hH : 0 < H) (hscale : 48*H ≤ α)
    (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (bound : ∀ᶠ t in atTop, slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t) ≤ H) :
    ∀ᶠ t in atTop, slope^(K t)*input α ε (diagRun α ε K η t) ≤
      H*(12/α)*Real.exp 1 := by
  let a (t : ℕ) := slope^(K t)
  let B (t : ℕ) := 1+elapsed (fun j ↦ η j*a j) t
  let r (t : ℕ) := a t/B t
  let u (t : ℕ) := η t*r t
  let w := diagRun α ε K η
  let v (t : ℕ) := score α (w t)
  let L (t : ℕ) := Real.log (B t)-v t
  let q := 12/α
  have hq : 0 < q := by dsimp [q]; positivity
  have ha (t : ℕ) : 1 ≤ a t := one_le_pow₀ (show 1 ≤ slope by norm_num [slope])
  have Bge (t : ℕ) : 1+elapsed η t ≤ B t := by
    dsimp [B,elapsed]
    gcongr with j
    exact le_mul_of_one_le_right (hη j) (ha j)
  have Bpos (t : ℕ) : 0 < B t := by
    have h := Finset.sum_nonneg (s:=Finset.range t) (fun j _ ↦ hη j)
    change 0 ≤ elapsed η t at h
    linarith [Bge t]
  have Binf : Tendsto B atTop atTop := tendsto_atTop_mono
    (fun t ↦ show elapsed η t ≤ B t by linarith [Bge t]) hin
  have rp (t : ℕ) : 0 < r t := div_pos (by linarith [ha t]) (Bpos t)
  have up (t : ℕ) : 0 ≤ u t := mul_nonneg (hη t) (rp t).le
  have rt : ∀ᶠ t in atTop, r t ≤ H := bound
  have logstep (t : ℕ) : Real.log (B (t+1))-Real.log (B t) ≤ u t := by
    have step : B (t+1)=B t*(1+u t) := by
      have bs : B (t+1) = B t + η t*a t := by
        dsimp [B]; rw [elapsed_succ]; ring
      rw [bs]
      dsimp only [u,r]
      field_simp [(Bpos t).ne']
    rw [step, Real.log_mul (Bpos t).ne' (by linarith [up t] : 1+u t ≠ 0)]
    linarith [Real.log_le_sub_one_of_pos (by linarith [up t] : 0 < 1+u t)]
  have logsum (t : ℕ) : Real.log (B t) ≤ elapsed u t := by
    induction t with
    | zero => simp [B,elapsed]
    | succ t ih => rw [elapsed_succ]; linarith [logstep t]
  have uinf := tendsto_atTop_mono logsum (Real.tendsto_log_atTop.comp Binf)
  have usmall : ∀ᶠ t in atTop, 2*(1:ℝ)*u t ≤ 1 := by
    filter_upwards [rt,hz.eventually_le_const (show 0 < 1/(2*H) by positivity)] with t hr ht
    have hh := (le_div_iff₀ (show 0 < 2*H by positivity)).mp ht
    dsimp [u]
    nlinarith only [mul_le_mul_of_nonneg_left hr (hη t),hh]
  have actual (t : ℕ) := diagonal_score_step α ε K η t
  have nonneg (t : ℕ) : 0 ≤ response (K t) (2*input α ε (w t)) ∧
      0 ≤ response (K t) (input α ε (w t)) := by
    obtain ⟨hs,ht⟩ := input_range hα hε (w t)
    exact ⟨(response_bounds _ (by linarith) ht).1,(response_bounds _ hs.le (by linarith)).1⟩
  have rise (t : ℕ) : L (t+1)-L t ≤ 1*u t := by
    have ht := actual t
    change v (t+1)-v t = _ at ht
    have hh := nonneg t
    have inc : 0 ≤ v (t+1)-v t := by
      rw [ht]
      exact mul_nonneg (mul_nonneg hα.le (hη t)) (by linarith [hh.1,hh.2])
    dsimp [L]
    linarith [logstep t]
  have qα : α*q = 12 := by dsimp [q]; field_simp
  have exp_id (t : ℕ) : Real.exp (Real.log (α/ε)+L t) =
      (α/ε)*B t/Real.exp (v t) := by
    rw [Real.exp_add, Real.exp_log (div_pos hα hε)]
    dsimp [L]
    rw [Real.exp_sub, Real.exp_log (Bpos t)]
    ring
  have drop : ∀ᶠ t in atTop, Real.log q ≤ Real.log (α/ε)+Real.log slope*(0:ℝ)+L t →
      L (t+1)-L t ≤ -2*(1:ℝ)*u t := by
    filter_upwards [rt,(tendsto_atTop.mp Binf) (q*Real.sqrt 5)] with t hr hB hy
    have et := Real.exp_le_exp.mpr (show Real.log q ≤ Real.log (α/ε)+L t by simpa using hy)
    rw [Real.exp_log hq,exp_id] at et
    have ee := (le_div_iff₀ (Real.exp_pos _)).mp et
    have ee' : q*(ε*Real.exp (v t)) ≤ B t*α := by
      have hh := mul_le_mul_of_nonneg_right ee hε.le
      field_simp [hε.ne'] at hh
      linarith
    have hden : 0 < Real.sqrt 5*α+ε*Real.exp (v t) := by positivity
    have bs : q/2 ≤ B t*input α ε (w t) := by
      unfold input
      change q/2 ≤ B t*(α/(Real.sqrt 5*α+ε*Real.exp (v t)))
      rw [←mul_div_assoc, le_div_iff₀ hden]
      nlinarith only [ee',mul_le_mul_of_nonneg_right hB hα.le]
    have ar : r t*B t = a t := div_mul_cancel₀ _ (Bpos t).ne'
    have low : r t*(q/2) ≤ slope^(K t)*input α ε (w t) := by
      have h := mul_le_mul_of_nonneg_left bs (rp t).le
      simpa only [← mul_assoc,ar,a] using h
    have small : r t*(q/2) ≤ 1/8 := by
      dsimp [q]
      field_simp
      linarith
    obtain ⟨hs,ht⟩ := input_range hα hε (w t)
    have low' := response_threshold (K t) hs.le (by linarith)
      (show 0 < r t*(q/2) by positivity [rp t]) small low
    have hslope : 3*r t ≤ α*(2*response (K t) (2*input α ε (w t))+
        response (K t) (input α ε (w t))) := by
      nlinarith only [mul_le_mul_of_nonneg_left low' hα.le,
        mul_nonneg hα.le (nonneg t).1,congrArg (fun x : ℝ ↦ x*r t) qα]
    have changev := actual t
    change v (t+1)-v t = _ at changev
    have inc : 3*u t ≤ v (t+1)-v t := by
      dsimp [u]; rw [changev]
      linarith only [mul_le_mul_of_nonneg_right hslope (hη t)]
    dsimp [L]
    linarith [logstep t]
  have growth : BoundedRise (fun _ ↦ 0) u 0 1 := by
    refine ⟨0, fun j t _ hjt ↦ ?_⟩
    simpa using sub_nonneg.mpr (elapsed_mono up hjt)
  have confined := log_barrier (L:=L) (c:=Real.log (α/ε)) (u:=Real.log q)
    (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) < 1) up uinf growth usmall
    (Eventually.of_forall rise) (by simpa using drop)
  filter_upwards [confined,rt] with t ht hr
  have hx := Real.exp_le_exp.mpr (show Real.log (α/ε)+L t ≤ Real.log q+1 by simpa using ht)
  rw [exp_id, Real.exp_add,Real.exp_log hq] at hx
  have din := div_le_div_of_nonneg_left hα.le
    (mul_pos hε (Real.exp_pos (v t))) (le_add_of_nonneg_left (by positivity : 0 ≤ Real.sqrt 5*α))
  have hb : B t*input α ε (w t) ≤ q*Real.exp 1 := by
    calc
      _ ≤ B t*(α/(ε*Real.exp (v t))) := mul_le_mul_of_nonneg_left din (Bpos t).le
      _ = (α/ε)*B t/Real.exp (v t) := by ring
      _ ≤ _ := hx
  calc
    _ = r t*(B t*input α ε (w t)) := by rw [←mul_assoc]; dsimp [r,a]; rw [div_mul_cancel₀ _ (Bpos t).ne']
    _ ≤ H*(q*Real.exp 1) := mul_le_mul hr hb (mul_nonneg (Bpos t).le (input_range hα hε _).1.le) hH.le
    _ = _ := by ring

/-- An eventual cap on current amplification relative to its accumulated history
forces the actual matrix margin close to five sixths at all large data scales. -/
theorem accumulated_matrix_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {ε H : ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (bound : ∀ᶠ t in atTop, slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t) ≤ H) :
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 ↦ diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ 2*(12*Real.exp 1*H/α)^2 := by
  let A := 12*Real.exp 1*H
  have hA : 0 < A := by dsimp [A]; positivity
  filter_upwards [eventually_ge_atTop (max (48*H) (4*A))] with α hα
  obtain ⟨hs,ht⟩ := max_le_iff.mp hα
  have hp : 0 < α := by linarith
  have cap := accumulated_input hp hε hH hs hη hz hin bound
  have id : H*(12/α)*Real.exp 1=A/α := by dsimp [A]; ring
  rw [id] at cap
  have result := margin_from_input hp hε (div_pos hA hp) ((div_le_iff₀ hp).mpr (by linarith))
    K hη hin cap
  simpa only [diagonal_trajectory,diagonal_fraction,A] using result

/-- If relative amplification tends to zero, the true two-by-two trajectory
attains exactly five sixths of the optimal spectral margin at every scale. -/
theorem accumulated_matrix_limit {K : ℕ → ℕ} {η : ℕ → ℝ} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (small : Tendsto (fun t ↦ slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t))
      atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 ↦ diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 (5/6)) := by
  simp only [diagonal_trajectory, diagonal_fraction]
  apply Metric.tendsto_nhds.mpr
  intro e he
  let δ := min (1/4 : ℝ) (e/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hquarter : δ ≤ 1/4 := min_le_left _ _
  let c := (12/α)*Real.exp 1
  have hc : 0 < c := by dsimp [c]; positivity
  let H := min (α/48) (δ/c)
  have hH : 0 < H := lt_min (by positivity) (div_pos hδ hc)
  have hs : 48*H ≤ α := by linarith [min_le_left (α/48) (δ/c)]
  have cap := accumulated_input hα hε hH hs hη hz hin (small.eventually_le_const hH)
  have near : ∀ᶠ t in atTop, slope^(K t)*input α ε (diagRun α ε K η t) ≤ δ := by
    filter_upwards [cap] with t ht
    have leH : H ≤ δ/c := min_le_right _ _
    exact ht.trans (by simpa only [c,←mul_assoc] using (le_div_iff₀ hc).mp leH)
  filter_upwards [margin_from_input hα hε hδ hquarter K hη hin near] with t ht
  rw [Real.dist_eq]
  have hhalf : δ ≤ e/2 := min_le_right _ _
  nlinarith [mul_le_mul_of_nonneg_right hquarter hδ.le]

end MuonMargin
