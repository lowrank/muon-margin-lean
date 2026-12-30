module

public import MuonMargin.Components
public import MuonMargin.Loss
public import MuonMargin.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n r : ℕ}

omit [InnerProductSpace ℝ E] in
theorem input_factor {ε β : ℝ} (he : 0 < ε) (hb : 0 < β) (z : E) :
    0 < β/(ε+β*‖z‖) ∧ β/(ε+β*‖z‖)*‖z‖ ≤ 1 := by
  have hd : 0 < ε+β*‖z‖ := by positivity
  refine ⟨div_pos hb hd,?_⟩
  rw [div_mul_eq_mul_div,div_le_one hd]; linarith

theorem update_bound (P : Components E (r+1)) (A : Fin (n+1) → E) {α ε : ℝ}
    (hα : 0 < α) (he : 0 < ε) (k : ℕ) (w : E) :
    ‖update P A α ε k w‖ ≤ (r+1:ℕ)*(5/4:ℝ) :=
  let h := input_factor he (mul_pos hα (loss_pos A α w)) (meanData A α w)
  direction_bound P _ _ h.1.le h.2

theorem update_pair_nonneg (P : Components E (r+1)) (A : Fin (n+1) → E) {α ε : ℝ}
    (hα : 0 < α) (he : 0 < ε) (k : ℕ) (w : E) :
    0 ≤ inner ℝ (meanData A α w) (update P A α ε k w) := by
  let z := meanData A α w
  let β := α*loss A α w
  let a := β/(ε+β*‖z‖)
  have h := input_factor he (mul_pos hα (loss_pos A α w)) z
  change 0 < a ∧ a*‖z‖ ≤ 1 at h
  have hh := direction_pair P z k h.1.le h.2 0
  refine le_trans ?_ hh
  exact mul_nonneg (response_bounds k (mul_nonneg h.1.le (norm_nonneg _))
    ((mul_le_mul_of_nonneg_left (part_le P z 0) h.1.le).trans h.2)).1 (norm_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem amplified_factor {ε β : ℝ} (he : 0 < ε) (hb : 0 < β) (k : ℕ) (z : E) :
    let x := slope^k*β/ε
    slope^k*(β/(ε+β*‖z‖)) = x/(1+‖z‖*x/slope^k) := by
  have hp := pow_pos (show 0 < slope by norm_num [slope]) k
  dsimp only
  field_simp

theorem log_amplified {α ε L : ℝ} (hα : 0 < α) (he : 0 < ε) (hL : 0 < L) (k : ℕ) :
    Real.exp (Real.log (α/ε)+Real.log slope*(k:ℝ)+Real.log L)=slope^k*(α*L)/ε := by
  rw [Real.exp_add,Real.exp_add,Real.exp_log hL,Real.exp_log (div_pos hα he),
    mul_comm (Real.log slope),Real.exp_nat_mul,Real.exp_log (show 0<slope by norm_num [slope])]
  ring

/-- A nontrivial amplified input forces a definite alignment with the weighted gradient. -/
theorem pair_above_threshold (P : Components E (r+1)) (A : Fin (n+1) → E)
    {α ε R m q : ℝ} (hα : 0 < α) (he : 0 < ε) (hm : 0 < m) (hq : 0 < q)
    (hqR : q*R ≤ 1) (hmq : m*q/2 ≤ 1/8) (k : ℕ) (w : E)
    (hn : ‖meanData A α w‖ ≤ R) (hg : m ≤ ‖meanData A α w‖/(r+1:ℕ))
    (hx : q ≤ slope^k*(α*loss A α w)/ε) :
    m^2*q/4 ≤ inner ℝ (meanData A α w) (update P A α ε k w) := by
  let z := meanData A α w
  let β := α*loss A α w
  let a := β/(ε+β*‖z‖)
  let x := slope^k*β/ε
  have hb : 0 < β := mul_pos hα (loss_pos A α w)
  have hh := input_factor he hb z
  change 0 < a ∧ a*‖z‖ ≤ 1 at hh
  have hpow : 1 ≤ slope^k := one_le_pow₀ (by norm_num [slope])
  have hpow' : 0 < slope^k := by linarith
  have hx' : q ≤ x := hx
  have hxp : 0 ≤ x := hq.le.trans hx'
  have hzR : ‖z‖ ≤ R := hn
  have hcoef : q*‖z‖ ≤ 1 := (mul_le_mul_of_nonneg_left hzR hq.le).trans hqR
  have hden := div_le_self (mul_nonneg (norm_nonneg z) hxp) hpow
  have hden' : 0 < 1+‖z‖*x/slope^k := by positivity
  have hcs : q/2 ≤ slope^k*a := by
    rw [show slope^k*a=x/(1+‖z‖*x/slope^k) from amplified_factor he hb k z]
    apply (le_div_iff₀ hden').2
    nlinarith only [mul_le_mul_of_nonneg_right hcoef hxp,mul_le_mul_of_nonneg_left hden hq.le,hx']
  obtain ⟨j,hj⟩ := large_part P z
  have hs : m ≤ ‖P.part z j‖ := hg.trans hj
  have hinput := (mul_le_mul_of_nonneg_left (part_le P z j) hh.1.le).trans hh.2
  have hprod : m*q/2 ≤ slope^k*(a*‖P.part z j‖) := by
    nlinarith only [mul_le_mul hcs hs hm.le (by positivity : 0 ≤ slope^k*a),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ q/2 by positivity)]
  have hresp := response_threshold k (mul_nonneg hh.1.le (norm_nonneg _)) hinput
    (show 0<m*q/2 by positivity) hmq hprod
  have hp := direction_pair P z k hh.1.le hh.2 j
  change m^2*q/4 ≤ inner ℝ z (direction P k a z)
  nlinarith only [hp,mul_le_mul_of_nonneg_right hresp (norm_nonneg (P.part z j)),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ m*q/2/2 by positivity)]

/-- The loss can be tested at any lower count even when the actual counts jump. -/
theorem sample_amplification_of_le (P : Components E (r+1)) {A : Fin (n+1) → E} {u w₀ : E}
    {α ε R g q D v : ℝ} (hmarg : MaxMargin A u g) (hR : ∀ i, ‖A i‖ ≤ R)
    (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v) (hq : 0 < q)
    (hqR : q*R ≤ 1) (hmq : (g/(r+1:ℕ))*q/2 ≤ 1/8)
    (hscale : 12*v ≤ α*(g/(r+1:ℕ))^2*q)
    {J K : ℕ → ℕ} (le_count : ∀ t, J t ≤ K t) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hzero : Tendsto η atTop (𝓝 0)) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise J η D v) :
    ∀ᶠ t in atTop, slope^(J t)*(α*loss A α (run P A w₀ α ε K η t))/ε ≤ Real.exp (D+1)*q := by
  let W := run P A w₀ α ε K η
  let d t := update P A α ε (K t) (W t)
  let L t := loss A α (W t)
  let a t := inner ℝ (meanData A α (W t)) (d t)
  let B : ℝ := (r+1:ℕ)*(5/4)
  let m := g/(r+1:ℕ)
  have hm : 0 < m := div_pos hmarg.1 (by positivity)
  have hBp : 0 < B := by dsimp [B]; positivity
  have hRp : 0 ≤ R := (norm_nonneg (A 0)).trans (hR 0)
  have hb (t : ℕ) : ‖d t‖ ≤ B := update_bound _ _ hα he _ _
  have hLp (t : ℕ) : 0 < L t := loss_pos _ _ _
  have hnet : Tendsto (fun t => (α*R*B)*η t) atTop (𝓝 0) := by simpa using hzero.const_mul (α*R*B)
  have hnet' : Tendsto (fun t => (α*R*B)^2*η t) atTop (𝓝 0) := by simpa using hzero.const_mul ((α*R*B)^2)
  have hstep : ∀ᶠ t in atTop, Real.log (L (t+1))-Real.log (L t) ≤ -α*η t*a t+v*η t := by
    filter_upwards [hnet.eventually_le_const (by norm_num : (0:ℝ)<1),hnet'.eventually_le_const hv] with t ht ht'
    have hd : α*η t*R*‖d t‖ ≤ (α*R*B)*η t := by
      nlinarith only [mul_le_mul_of_nonneg_left (hb t) (mul_nonneg (mul_nonneg hα.le (hη t)) hRp)]
    have hh := logloss_step (W t) (d t) hR hα.le (hη t) (hd.trans ht)
    change Real.log (L (t+1))-Real.log (L t) ≤ -α*η t*a t+(α*η t*R*‖d t‖)^2 at hh
    have hs := mul_self_le_mul_self (show 0 ≤ α*η t*R*‖d t‖ by positivity [hη t]) hd
    nlinarith only [hh,hs,mul_le_mul_of_nonneg_right ht' (hη t)]
  have hsmall : ∀ᶠ t in atTop, 2*v*η t ≤ 1 := by
    have hh : Tendsto (fun t => (2*v)*η t) atTop (𝓝 0) := by simpa using hzero.const_mul (2*v)
    exact hh.eventually_le_const (by norm_num)
  have rise := hstep.mono (fun t ht => ht.trans (by
    have hn : 0 ≤ a t := update_pair_nonneg _ _ hα he _ _
    nlinarith only [mul_nonneg (mul_nonneg hα.le (hη t)) hn] : _ ≤ v*η t))
  have drop : ∀ᶠ t in atTop, Real.log q ≤ Real.log (α/ε)+Real.log slope*(J t:ℝ)+Real.log (L t) →
      Real.log (L (t+1))-Real.log (L t) ≤ -2*v*η t := by
    filter_upwards [hstep] with t ht hthreshold
    have hexp := Real.exp_le_exp.mpr hthreshold
    rw [Real.exp_log hq, log_amplified hα he (hLp t)] at hexp
    have compare := pow_le_pow_right₀ (show 1 ≤ slope by norm_num [slope]) (le_count t)
    have hbelow : q ≤ slope^(K t)*(α*L t)/ε := hexp.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right compare (mul_nonneg hα.le (hLp t).le)) he.le)
    have hlo : m^2*q/4 ≤ a t := pair_above_threshold P A hα he hm hq hqR hmq (K t) (W t)
      (mean_upper hR _ _) (div_le_div_of_nonneg_right (mean_lower hmarg _ _) (by positivity)) hbelow
    have ha : 3*v ≤ α*a t := by nlinarith only [hscale,mul_le_mul_of_nonneg_left hlo hα.le]
    linarith only [ht,mul_le_mul_of_nonneg_right ha (hη t)]
  have hbar := log_barrier (L:=fun t => Real.log (L t)) hD hv hη hinfty hg hsmall rise drop
  filter_upwards [hbar] with t ht
  have hh := Real.exp_le_exp.mpr ht
  rw [log_amplified hα he (hLp t),show Real.log q+D+1=Real.log q+(D+1) by ring,
    Real.exp_add,Real.exp_log hq] at hh
  linarith

/-- Uniform eventual confinement of the amplified loss for any finite separable sample. -/
theorem sample_amplification (P : Components E (r+1)) {A : Fin (n+1) → E} {u w₀ : E}
    {α ε R g q D v : ℝ} (hmarg : MaxMargin A u g) (hR : ∀ i, ‖A i‖ ≤ R)
    (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v) (hq : 0 < q)
    (hqR : q*R ≤ 1) (hmq : (g/(r+1:ℕ))*q/2 ≤ 1/8)
    (hscale : 12*v ≤ α*(g/(r+1:ℕ))^2*q)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hzero : Tendsto η atTop (𝓝 0)) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∀ᶠ t in atTop, slope^(K t)*(α*loss A α (run P A w₀ α ε K η t))/ε ≤ Real.exp (D+1)*q :=
  sample_amplification_of_le P hmarg hR hα he hD hv hq hqR hmq hscale
    (fun _ ↦ le_rfl) hη hzero hinfty hg

end MuonMargin
