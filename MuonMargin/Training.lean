module

public import MuonMargin.Amplification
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

theorem path_bound {w d : ℕ → E} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hs : ∀ t, w (t+1)=w t+η t • d t) (t : ℕ) :
    ‖w t‖ ≤ ‖w 0‖+elapsed (fun j => η j*‖d j‖) t := by
  induction t with
  | zero => simp [elapsed]
  | succ t ih =>
    rw [hs,elapsed_succ]
    have h := norm_add_le (w t) (η t • d t)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hη t)] at h
    linarith

/-- The actual path length diverges at every data scale, independent of the counts. -/
theorem path_infty (P : Components E (r+1)) {A : Fin (n+1) → E} {u w₀ : E}
    {α ε R g : ℝ} (hmarg : MaxMargin A u g) (hR : ∀ i, ‖A i‖ ≤ R)
    (hα : 0 < α) (he : 0 < ε) (K : ℕ → ℕ) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop) :
    let w := run P A w₀ α ε K η
    Tendsto (elapsed (fun t => η t*‖update P A α ε (K t) (w t)‖)) atTop atTop := by
  let w := run P A w₀ α ε K η
  let d t := update P A α ε (K t) (w t)
  let h t := η t*‖d t‖
  change Tendsto (elapsed h) atTop atTop
  have hRp : 0 < R := hmarg.1.trans_le ((mean_lower hmarg α w₀).trans (mean_upper hR α w₀))
  have hm : 0 < g/(r+1:ℕ) := div_pos hmarg.1 (by positivity)
  let m := g/(r+1:ℕ)
  apply (elapsed_mono (fun t => mul_nonneg (hη t) (norm_nonneg _))).tendsto_atTop_atTop
  intro B
  by_contra! hB
  let M := ‖w 0‖+B
  have hW (t : ℕ) : ‖w t‖ ≤ M := by
    have hh := path_bound (w:=w) (d:=d) hη (fun _ => rfl) t
    dsimp only [M]; linarith [hB t]
  let b := Real.exp (-Real.log (n+1:ℕ)-α*R*M)
  have hb : 0 < b := Real.exp_pos _
  have low (t : ℕ) : b ≤ loss A α (w t) := by
    have hh := individual_score (A:=A) (α:=α) (w t) (0:Fin (n+1))
    have hraw := (real_inner_le_norm (A 0) (w t)).trans (mul_le_mul (hR 0) (hW t) (norm_nonneg _) hRp.le)
    apply (Real.le_log_iff_exp_le (loss_pos _ _ _)).1
    nlinarith only [hh,mul_le_mul_of_nonneg_left hraw hα.le]
  let q := min (α*b/ε) (min (1/R) (1/(4*m)))
  have hq : 0 < q := lt_min (div_pos (mul_pos hα hb) he)
    (lt_min (one_div_pos.mpr hRp) (one_div_pos.mpr (by change 0<4*(g/(r+1:ℕ)); positivity)))
  have hqR := (le_div_iff₀ hRp).1 ((min_le_right _ _).trans (min_le_left _ _) : q ≤ 1/R)
  have hqm := (le_div_iff₀ (show 0<4*m by dsimp [m]; positivity)).1
    ((min_le_right _ _).trans (min_le_right _ _) : q ≤ 1/(4*m))
  have hd (t : ℕ) : m^2*q/(4*R) ≤ ‖d t‖ := by
    have hs : q ≤ slope^(K t)*(α*loss A α (w t))/ε := calc
      q ≤ α*b/ε := min_le_left _ _
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ he.le
        exact (mul_le_mul_of_nonneg_left (low t) hα.le).trans
          (le_mul_of_one_le_left (mul_nonneg hα.le (loss_pos _ _ _).le) (one_le_pow₀ (by norm_num [slope])))
    have hh := pair_above_threshold P A hα he hm hq hqR (by change m*q/2 ≤ 1/8; linarith)
      (K t) (w t) (mean_upper hR _ _)
      (div_le_div_of_nonneg_right (mean_lower hmarg _ _) (by positivity)) hs
    change m^2*q/4 ≤ inner ℝ (meanData A α (w t)) (d t) at hh
    have hup := (real_inner_le_norm (meanData A α (w t)) (d t)).trans
      (mul_le_mul_of_nonneg_right (mean_upper hR _ _) (norm_nonneg _))
    apply (div_le_iff₀ (by positivity)).2
    linarith
  let c := m^2*q/(4*R)
  have hc : 0 < c := by dsimp only [c]; positivity [hm]
  have hsum (t : ℕ) : c*elapsed η t ≤ elapsed h t := by
    induction t with
    | zero => simp [elapsed]
    | succ t ih =>
      rw [elapsed_succ,elapsed_succ]
      change _ ≤ elapsed h t+η t*‖d t‖
      linarith only [ih,mul_le_mul_of_nonneg_left (hd t) (hη t)]
  obtain ⟨t,ht⟩ := ((tendsto_atTop.1 hinfty) (B/c)).exists
  have hh := (div_le_iff₀ hc).1 ht
  linarith only [hh,hsum t,hB t]

private theorem angle_of_error {z d : E} {c θ : ℝ} (hc : 0 ≤ c) (_ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (he : ‖d-c • z‖ ≤ θ*c*‖z‖) : (1-2*θ)*‖z‖*‖d‖ ≤ inner ℝ z d := by
  have hz := real_inner_le_norm z (c • z-d)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_sub_rev] at hz
  have hnorm : ‖d‖ ≤ (1+θ)*c*‖z‖ := by
    have htriangle : ‖d‖ ≤ ‖d-c • z‖+‖c • z‖ := by
      simpa using (norm_add_le (d-c • z) (c • z))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at htriangle
    linarith
  have hu := mul_le_mul_of_nonneg_left hnorm (mul_nonneg (show 0 ≤ 1-2*θ by linarith) (norm_nonneg z))
  have hl := mul_le_mul_of_nonneg_left he (norm_nonneg z)
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg θ) hc) (sq_nonneg ‖z‖)
  nlinarith only [hz,hu,hl,hpos]

/-- The near-linear singular responses imply a near-optimal Frobenius update direction. -/
theorem late_alignment (P : Components E (r+1)) {A : Fin (n+1) → E} {u : E}
    {α ε R g δ : ℝ} (hmarg : MaxMargin A u g) (hR : ∀ i, ‖A i‖ ≤ R)
    (hα : 0 < α) (he : 0 < ε) (hδ : 0 ≤ δ)
    (hθ : (r+1:ℕ)*R^2*δ^2 ≤ 1/2) (k : ℕ) (w : E)
    (hcap : slope^k*(α*loss A α w)/ε ≤ δ) :
    (1-2*((r+1:ℕ)*R^2*δ^2))*g*‖update P A α ε k w‖ ≤
      inner ℝ (meanData A α w) (update P A α ε k w) := by
  let z := meanData A α w
  let β := α*loss A α w
  let a := β/(ε+β*‖z‖)
  let c := slope^k*a
  let θ : ℝ := (r+1:ℕ)*R^2*δ^2
  have hb : 0 < β := mul_pos hα (loss_pos _ _ _)
  have hf := input_factor he hb z
  change 0 < a ∧ a*‖z‖ ≤ 1 at hf
  have hsl : 0 < slope := by norm_num [slope]
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg hsl.le _) hf.1.le
  have hcd : c ≤ δ := by
    have ha : a ≤ β/ε := div_le_div_of_nonneg_left hb.le he (by
      change ε ≤ ε+β*‖z‖; exact le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg z)))
    have hh := mul_le_mul_of_nonneg_left ha (pow_nonneg hsl.le k)
    change slope^k*a ≤ δ
    calc
      _ ≤ slope^k*(β/ε) := hh
      _ = slope^k*β/ε := by ring
      _ ≤ δ := hcap
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have hz : ‖z‖ ≤ R := mean_upper hR _ _
  have hprod : c*‖z‖ ≤ δ*R := mul_le_mul hcd hz (norm_nonneg _) hδ
  have hs := mul_self_le_mul_self (mul_nonneg hc (norm_nonneg z)) hprod
  have htmp := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (show 0 ≤ ((r+1:ℕ):ℝ) by positivity) (mul_nonneg hc (norm_nonneg z)))
  have herr := direction_linearization P z k hf.1.le hf.2
  change ‖direction P k a z-c • z‖ ≤ (r+1:ℕ)*(c*‖z‖)^3 at herr
  have herr' : ‖direction P k a z-c • z‖ ≤ θ*c*‖z‖ := by
    dsimp only [θ]; nlinarith only [htmp,herr]
  have hal := angle_of_error hc ht hθ herr'
  have hcoef : 0 ≤ 1-2*θ := by change θ ≤ 1/2 at hθ; linarith
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mean_lower hmarg α w) hcoef) (norm_nonneg _)).trans hal

end MuonMargin
