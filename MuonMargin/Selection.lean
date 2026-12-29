module

public import MuonMargin.Geometry
public import MuonMargin.Training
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

/-- Confinement at a fixed positive threshold implies loss convergence and angular control. -/
theorem selection_from_cap (P : Components E (r+1)) {A : Fin (n+1) → E} {u w₀ : E}
    {α ε R g δ : ℝ} (hmarg : MaxMargin A u g) (hR : ∀ i, ‖A i‖ ≤ R)
    (hα : 0 < α) (he : 0 < ε) (hδ : 0 < δ) (hθ : (r+1:ℕ)*R^2*δ^2 ≤ 1/16)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (hcap : ∀ᶠ t in atTop, slope^(K t)*(α*loss A α (run P A w₀ α ε K η t))/ε ≤ δ) :
    let w := run P A w₀ α ε K η
    Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ‖normalized (w t)-u‖ ≤ 5*((r+1:ℕ):ℝ)*R*δ := by
  let w := run P A w₀ α ε K η
  let d t := update P A α ε (K t) (w t)
  let L t := loss A α (w t)
  let h t := η t*‖d t‖
  let H := elapsed h
  let θ : ℝ := (r+1:ℕ)*R^2*δ^2
  have Hg := hmarg.1
  have hRp : 0 < R := Hg.trans_le ((mean_lower hmarg α w₀).trans (mean_upper hR α w₀))
  have hθp : 0 < θ := by dsimp [θ]; positivity
  change θ ≤ 1/16 at hθ
  have hinf : Tendsto H atTop atTop := path_infty P hmarg hR hα he K hη hin
  have hpath (t : ℕ) : ‖w t‖ ≤ ‖w 0‖+H t := path_bound hη (fun _ => rfl) t
  have hhn (t : ℕ) : 0 ≤ h t := mul_nonneg (hη t) (norm_nonneg _)
  let B : ℝ := (r+1:ℕ)*(5/4)
  have hB (t : ℕ) : ‖d t‖ ≤ B := update_bound _ _ hα he _ _
  have hzero : Tendsto h atTop (𝓝 0) := by
    apply squeeze_zero hhn (fun t => mul_le_mul_of_nonneg_left (hB t) (hη t))
    simpa using hz.mul_const B
  have hsmall : ∀ᶠ t in atTop, α*R*h t ≤ 1 ∧ (α*R)^2*h t ≤ α*g*θ := by
    have h₁ : Tendsto (fun t => (α*R)*h t) atTop (𝓝 0) := by simpa using hzero.const_mul (α*R)
    have h₂ : Tendsto (fun t => (α*R)^2*h t) atTop (𝓝 0) := by simpa using hzero.const_mul ((α*R)^2)
    exact (h₁.eventually_le_const (by norm_num)).and (h₂.eventually_le_const (by positivity))
  let c := α*g*(1-3*θ)
  have hcp : 0 < c := mul_pos (mul_pos hα Hg) (by linarith)
  have decrease : ∀ᶠ t in atTop, Real.log (L (t+1))-Real.log (L t) ≤ -c*h t := by
    filter_upwards [hsmall,hcap] with t ht htcap
    have hsm : α*η t*R*‖d t‖ ≤ 1 := by
      have hh := ht.1; dsimp only [h] at hh; linarith
    have hh := logloss_step (w t) (d t) hR hα.le (hη t) hsm
    change Real.log (L (t+1))-Real.log (L t) ≤ _ at hh
    have ha := late_alignment P hmarg hR hα he hδ.le (by change θ ≤ 1/2; linarith) (K t) (w t) htcap
    change (1-2*θ)*g*‖d t‖ ≤ inner ℝ (meanData A α (w t)) (d t) at ha
    have hr := mul_le_mul_of_nonneg_right ht.2 (hhn t)
    have hh' := mul_le_mul_of_nonneg_left ha (mul_nonneg hα.le (hη t))
    dsimp only [c,h] at hr ⊢
    linarith only [hh,hr,hh']
  obtain ⟨N,hN⟩ := eventually_atTop.1 decrease
  have summed (t : ℕ) (ht : N ≤ t) : Real.log (L t) ≤ Real.log (L N)+c*H N-c*H t := by
    have hh := segment (f:=fun t => Real.log (L t)) (g:=fun t => -c*H t) ht
      (fun j hj _ => by
        have st : H (j+1)=H j+h j := elapsed_succ _ _
        rw [st]; linarith only [hN j hj])
    linarith
  let C := Real.log (L N)+c*H N
  have loglimit : Tendsto (fun t => Real.log (L t)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_ge_atTop N,(tendsto_atTop.1 hinf) ((C-b)/c)] with t ht hT
    have hL := (div_le_iff₀ hcp).1 hT
    have hsum := summed t ht
    dsimp only [C] at hL
    linarith
  constructor
  · have hh := Real.tendsto_exp_atBot.comp loglimit
    have hident (t : ℕ) : Real.exp (Real.log (L t))=L t := Real.exp_log (loss_pos A α (w t))
    simpa only [Function.comp_def,hident] using hh
  let c' := (1-4*θ)*g
  have hc' : 0 < c' := mul_pos (by linarith) Hg
  let Z := Real.log (n+1:ℕ)+C+α*c'*‖w 0‖
  have hgap : 0 < α*g*θ := by positivity
  filter_upwards [eventually_ge_atTop N,(tendsto_atTop.1 hinf) (Z/(α*g*θ)+1)] with t ht hT
  have hbig := (div_lt_iff₀ hgap).1 (show Z/(α*g*θ) < H t by linarith)
  have hh := summed t ht
  change Real.log (L t) ≤ C-c*H t at hh
  have hs (i : Fin (n+1)) : c'*‖w t‖ < inner ℝ (A i) (w t) := by
    have hraw := individual_score (A:=A) (α:=α) (w t) i
    change -Real.log (n+1:ℕ)-Real.log (L t) ≤ α*inner ℝ (A i) (w t) at hraw
    have hn := mul_le_mul_of_nonneg_left (hpath t) (mul_pos hα hc').le
    dsimp only [Z,c',c] at hbig hn hh ⊢
    apply lt_of_mul_lt_mul_left (a:=α) _ hα.le
    linarith only [hbig,hraw,hh,hn]
  have hw : w t ≠ 0 := by
    intro hw
    have hn := hs 0
    rw [hw,norm_zero,inner_zero_right,mul_zero] at hn
    exact hn.false
  have bound := margin_geometry hmarg (norm_normalized hw) (show 4*θ≤1 by linarith)
    (fun i => by rw [inner_normalized]; exact (le_div_iff₀ (norm_pos_iff.mpr hw)).2 (hs i).le)
  have hp : (1:ℝ) ≤ (r+1:ℕ) := by exact_mod_cast Nat.succ_pos r
  have hC : 0 ≤ 5*((r+1:ℕ):ℝ)*R*δ := by positivity
  have hcst : 16*θ ≤ (5*((r+1:ℕ):ℝ)*R*δ)^2 := by
    dsimp only [θ]
    have hf := mul_le_mul_of_nonneg_right hp (show 0 ≤ ((r+1:ℕ):ℝ)*R^2*δ^2 by positivity)
    nlinarith only [hf,mul_nonneg (show 0≤((r+1:ℕ):ℝ)^2 by positivity) (mul_nonneg (sq_nonneg R) (sq_nonneg δ))]
  change ‖normalized (w t)-u‖ ≤ _
  nlinarith only [bound,hcst,hC,sq_nonneg (‖normalized (w t)-u‖-(5*((r+1:ℕ):ℝ)*R*δ))]

end MuonMargin
