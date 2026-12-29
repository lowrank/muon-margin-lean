module

public import MuonMargin.Growth
public import MuonMargin.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology

namespace MuonMargin

private theorem input_range {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (w : Diagonal) :
    0 < input α ε w ∧ 2*input α ε w ≤ 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg 5
  have hd : 0 < Real.sqrt 5*α + ε*Real.exp (score α w) := by positivity
  refine ⟨div_pos hα hd,?_⟩
  unfold input
  rw [← mul_div_assoc,div_le_iff₀ hd]
  have hroot : (2:ℝ) ≤ Real.sqrt 5 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hroot hα.le, mul_pos hε (Real.exp_pos (score α w))]

theorem diagonal_nonneg {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (K : ℕ → ℕ) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (t : ℕ) :
    0 ≤ (diagRun α ε K η t).1 ∧ 0 ≤ (diagRun α ε K η t).2 := by
  induction t with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ t ih =>
    let w := diagRun α ε K η t
    obtain ⟨hs,ht⟩ := input_range hα hε w
    have h₁ := (response_bounds (K t) (show 0 ≤ 2*input α ε w by linarith) ht).1
    have h₂ := (response_bounds (K t) hs.le (show input α ε w ≤ 1 by linarith)).1
    exact ⟨add_nonneg ih.1 (mul_nonneg (hη t) h₁),add_nonneg ih.2 (mul_nonneg (hη t) h₂)⟩

private theorem diagonal_score_step (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    let w := diagRun α ε K η t
    score α (diagRun α ε K η (t+1))-score α w =
      α*η t*(2*response (K t) (2*input α ε w)+response (K t) (input α ε w)) := by
  dsimp [score,diagRun,diagStep]
  ring

/-- The upper-left entry tends to infinity along every admissible diagonal trajectory. -/
theorem first_entry_diverges {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (K : ℕ → ℕ) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop) :
    Tendsto (fun t => (diagRun α ε K η t).1) atTop atTop := by
  let w := diagRun α ε K η
  let s t := input α ε (w t)
  have h₁ (t : ℕ) := input_range hα hε (w t)
  have hpower (t : ℕ) : 1 ≤ slope^(K t) := one_le_pow₀ (by norm_num [slope])
  have bound (t : ℕ) : response (K t) (s t) ≤ 20*response (K t) (2*s t) := by
    obtain ⟨hs,ht⟩ := h₁ t
    change 0 < s t at hs
    change 2*s t ≤ 1 at ht
    have hz : 0 ≤ 2*s t := by linarith
    obtain ⟨_,hmax,hlin,_⟩ := response_bounds (K t) hs.le (by linarith)
    by_cases hb : 1/8 ≤ slope^(K t)*(2*s t)
    · linarith [response_threshold (K t) hz ht (b:=1/8) (by norm_num) le_rfl hb]
    · let x := slope^(K t)*(2*s t)
      have hx : 0 ≤ x := mul_nonneg (by positivity [hpower t]) hz
      have hx' : x ≤ 1/8 := le_of_not_ge hb
      have hsq := mul_self_le_mul_self hx hx'
      have hc : 0 ≤ 1/2-x^2 := by nlinarith
      have hlo := (response_bounds (K t) hz ht).2.2.2
      change x-x^3 ≤ _ at hlo
      have hxid : x = 2*(slope^(K t)*s t) := by dsimp [x]; ring
      nlinarith only [mul_nonneg hx hc,hlo,hxid,hlin,hx]
  have coord (t : ℕ) : (w t).2 ≤ 20*(w t).1 := by
    induction t with
    | zero => change (0:ℝ) ≤ 20*0; simp
    | succ t ih =>
      change (w t).2+η t*response (K t) (s t) ≤ 20*((w t).1+η t*response (K t) (2*s t))
      linarith [mul_le_mul_of_nonneg_left (bound t) (hη t)]
  have mon : Monotone (fun t => (w t).1) := monotone_nat_of_le_succ fun t => by
    change (w t).1 ≤ (w t).1+η t*response (K t) (2*s t)
    have hh := h₁ t
    apply le_add_of_nonneg_right
    exact mul_nonneg (hη t) (response_bounds _ (show 0 ≤ 2*input α ε (w t) by linarith [hh.1]) hh.2).1
  apply mon.tendsto_atTop_atTop
  intro C
  by_contra! h
  let H := Real.sqrt 5*α + ε*Real.exp (22*α*C)
  have hH : 0 < H := by dsimp [H]; positivity
  let b := min (1/8) (α/H)
  have hb : 0 < b := lt_min (by norm_num) (div_pos hα hH)
  have low (t : ℕ) : b/2 ≤ response (K t) (2*s t) := by
    have hs := h₁ t
    have hm : score α (w t) ≤ 22*α*C := by
      unfold score
      nlinarith [mul_le_mul_of_nonneg_left (coord t) hα.le, mul_lt_mul_of_pos_left (h t) hα]
    have hd : 0 < Real.sqrt 5*α + ε*Real.exp (score α (w t)) := by positivity
    have hd' : Real.sqrt 5*α + ε*Real.exp (score α (w t)) ≤ H := by
      dsimp [H]; gcongr
    have hz : b ≤ s t := (min_le_right _ _).trans (div_le_div_of_nonneg_left hα.le hd hd')
    apply response_threshold (K t) (show 0 ≤ 2*input α ε (w t) by linarith [hs.1]) hs.2 hb (min_le_left _ _)
    calc
      b ≤ 2*s t := by linarith
      _ ≤ slope^(K t)*(2*s t) := le_mul_of_one_le_left (by linarith) (hpower t)
  have linear (t : ℕ) : (b/2)*elapsed η t ≤ (w t).1 := by
    induction t with
    | zero => simp [elapsed,w,diagRun]
    | succ t ih =>
      rw [elapsed_succ]
      change _ ≤ (w t).1+η t*response (K t) (2*s t)
      linarith [mul_le_mul_of_nonneg_left (low t) (hη t)]
  obtain ⟨t,ht⟩ := ((tendsto_atTop.1 hinfty) (C/(b/2)+1)).exists
  have hdiv : C/(b/2) < elapsed η t := by linarith
  have hh := (div_lt_iff₀ (show 0<b/2 by linarith)).1 hdiv
  linarith [linear t,h t]

private theorem amplified_identity {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (k : ℕ) (w : Diagonal) :
    let P := slope^k
    let X := Real.exp (Real.log (α/ε)+Real.log slope*(k:ℝ)-score α w)
    P*input α ε w = X/(1+Real.sqrt 5*X/P) := by
  have hl : 0 < slope := by norm_num [slope]
  dsimp only
  rw [Real.exp_sub,Real.exp_add,mul_comm (Real.log slope),Real.exp_nat_mul,
      Real.exp_log hl, Real.exp_log (div_pos hα hε)]
  unfold input
  field_simp
  ring

/-- A uniform cap on the amplified smaller singular input, for the actual Muon iterates. -/
theorem diagonal_amplification {K : ℕ → ℕ} {η : ℕ → ℝ} {D v α ε q : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hα : 0 < α) (hε : 0 < ε)
    (hq : 0 < q) (hq' : q ≤ 1/8) (hscale : 8*v ≤ α*q)
    (hη : ∀ t, 0 ≤ η t) (hzero : Tendsto η atTop (𝓝 0))
    (hinfty : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v) :
    ∀ᶠ t in atTop, slope^(K t)*input α ε (diagRun α ε K η t) ≤ Real.exp (D+1)*q := by
  let w := diagRun α ε K η
  let Y (t : ℕ) := Real.log (α/ε)+Real.log slope*(K t:ℝ)-score α (w t)
  have hi (t : ℕ) := input_range hα hε (w t)
  have ppos (t : ℕ) : 0 < slope^(K t) := pow_pos (by norm_num [slope]) _
  have hnum : Real.sqrt 5*q ≤ 1 := by
    have hh := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have hr : Real.sqrt 5 ≤ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hr hq.le]
  have up (t : ℕ) : -score α (w (t+1))-(-score α (w t)) ≤ v*η t := by
    obtain ⟨hs,ht⟩ := hi t
    have h₁ := (response_bounds (K t) (show 0 ≤ 2*input α ε (w t) by linarith) ht).1
    have h₂ := (response_bounds (K t) hs.le (by linarith)).1
    have hh := diagonal_score_step α ε K η t
    change score α (w (t+1))-score α (w t)=_ at hh
    nlinarith only [hh,mul_nonneg (mul_nonneg hα.le (hη t)) (show 0 ≤ 2*response (K t)
      (2*input α ε (w t))+response (K t) (input α ε (w t)) by linarith),
      mul_nonneg hv.le (hη t)]
  have drop (t : ℕ) (ht : Real.log q ≤ Y t) :
      -score α (w (t+1))-(-score α (w t)) ≤ -2*v*η t := by
    have hX : q ≤ Real.exp (Y t) := by
      calc q = Real.exp (Real.log q) := (Real.exp_log hq).symm
           _ ≤ _ := Real.exp_le_exp.mpr ht
    have Xpos := Real.exp_pos (Y t)
    have pp : 1 ≤ slope^(K t) := one_le_pow₀ (by norm_num [slope])
    have hs := hi t
    have amp := amplified_identity hα hε (K t) (w t)
    change _ = Real.exp (Y t)/(1+Real.sqrt 5*Real.exp (Y t)/slope^(K t)) at amp
    have hden : Real.sqrt 5*Real.exp (Y t)/slope^(K t) ≤ Real.sqrt 5*Real.exp (Y t) :=
      div_le_self (by positivity) pp
    have hb : q/2 ≤ slope^(K t)*input α ε (w t) := by
      rw [amp, le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hnum Xpos.le,
        mul_le_mul_of_nonneg_left hden hq.le,hX]
    have h₂ := response_threshold (K t) hs.1.le (by linarith [hs.1,hs.2])
      (show 0 < q/2 by linarith) (by linarith) hb
    have h₁ := (response_bounds (K t) (show 0 ≤ 2*input α ε (w t) by linarith [hs.1]) hs.2).1
    have hh := diagonal_score_step α ε K η t
    change score α (w (t+1))-score α (w t)=_ at hh
    have hh' : 2*v ≤ α*(2*response (K t) (2*input α ε (w t))+response (K t) (input α ε (w t))) := by
      nlinarith only [hscale,mul_le_mul_of_nonneg_left h₂ hα.le,mul_nonneg hα.le h₁]
    linarith only [hh,mul_le_mul_of_nonneg_right hh' (hη t)]
  have hsmall : ∀ᶠ t in atTop, 2*v*η t ≤ 1 := by
    have hx := hzero.eventually_le_const (show (0:ℝ)<1/(2*v) by positivity)
    filter_upwards [hx] with t ht
    have h := (le_div_iff₀ (show 0 < 2*v by positivity)).1 ht
    linarith
  have hbar := log_barrier (K:=K) (L:=fun t => -score α (w t)) (c:=Real.log (α/ε))
    (u:=Real.log q) hD hv hη hinfty hg hsmall (Eventually.of_forall up)
    (Eventually.of_forall (fun t hh => drop t (by dsimp [Y]; linarith)))
  filter_upwards [hbar] with t ht
  have hyt : Y t ≤ Real.log q+(D+1) := by dsimp [Y]; linarith
  have hx := Real.exp_le_exp.mpr hyt
  rw [Real.exp_add,Real.exp_log hq] at hx
  have amp := amplified_identity hα hε (K t) (w t)
  change _ = Real.exp (Y t)/(1+Real.sqrt 5*Real.exp (Y t)/slope^(K t)) at amp
  rw [amp]
  have hd : 0 ≤ Real.sqrt 5*Real.exp (Y t)/slope^(K t) := by positivity [ppos t]
  have hu := div_le_self (Real.exp_pos (Y t)).le (show 1 ≤ 1+Real.sqrt 5*Real.exp (Y t)/slope^(K t) by linarith)
  linarith

end MuonMargin
