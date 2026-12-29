module

public import MuonMargin.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin

/-- Confinement of the amplified input gives a quadratic error for the margin fraction. -/
theorem margin_from_input {α ε δ : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (K : ℕ → ℕ) {η : ℕ → ℝ}
    (hη : ∀ t, 0 ≤ η t) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hcap : ∀ᶠ t in atTop, slope^(K t)*input α ε (diagRun α ε K η t) ≤ δ) :
    ∀ᶠ t in atTop, |marginFraction (diagRun α ε K η t)-5/6| ≤ 2*δ^2 := by
  let w := diagRun α ε K η
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcap
  have steps (t : ℕ) (ht : N ≤ t) :
      let a := (w (t+1)).1-(w t).1
      let b := (w (t+1)).2-(w t).2
      |2*b-a| ≤ 8*δ^2*a := by
    let s := input α ε (w t)
    let x := slope^(K t)*s
    have hd : 0 < Real.sqrt 5*α + ε*Real.exp (score α (w t)) := by positivity
    have hs : 0 ≤ s := (div_pos hα hd).le
    have hl : 1 ≤ slope^(K t) := one_le_pow₀ (by norm_num [slope])
    have h₀ : 0 ≤ x := mul_nonneg (by linarith) hs
    have hx : x ≤ δ := hN t ht
    have hsx : s ≤ x := le_mul_of_one_le_left hs hl
    have htwo : 2*s ≤ 1 := by linarith
    obtain ⟨_,_,u₁,l₁⟩ := response_bounds (K t) (show 0 ≤ 2*s by linarith) htwo
    obtain ⟨_,_,u₂,l₂⟩ := response_bounds (K t) hs (by linarith)
    have hid : slope^(K t)*(2*s)=2*x := by dsimp [x]; ring
    rw [hid] at u₁ l₁
    change _ ≤ x at u₂
    change x-x^3 ≤ _ at l₂
    have hsquare := mul_self_le_mul_self h₀ hx
    have hquarter := mul_self_le_mul_self hδ.le hδ'
    have hc : x^3 ≤ δ^2*x := by nlinarith only [mul_le_mul_of_nonneg_right hsquare h₀]
    have hc' : x^3 ≤ (1/16)*x := by
      nlinarith only [hc,mul_le_mul_of_nonneg_right hquarter h₀]
    have hlin : x ≤ response (K t) (2*s) := by nlinarith only [l₁,hc',h₀]
    have hmult := mul_le_mul_of_nonneg_left hlin (sq_nonneg δ)
    have h₁ : -8*δ^2*response (K t) (2*s) ≤ 2*response (K t) s-response (K t) (2*s) := by
      nlinarith only [l₂,u₁,hc,hmult,mul_nonneg (sq_nonneg δ) h₀]
    have h₂ : 2*response (K t) s-response (K t) (2*s) ≤ 8*δ^2*response (K t) (2*s) := by
      nlinarith only [u₂,l₁,hc,hmult]
    change |2*((w t).2+η t*response (K t) s-(w t).2)-
      ((w t).1+η t*response (K t) (2*s)-(w t).1)| ≤
      8*δ^2*((w t).1+η t*response (K t) (2*s)-(w t).1)
    exact abs_le.2 ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ (hη t)],
      by linarith only [mul_le_mul_of_nonneg_left h₂ (hη t)]⟩
  let err (t : ℕ) := 2*(w t).2-(w t).1
  let C := |err N|
  have hC : 0 ≤ C := abs_nonneg _
  have estimates (t : ℕ) (ht : N ≤ t) :
      |err t| ≤ C+8*δ^2*((w t).1-(w N).1) := by
    induction t, ht using Nat.le_induction with
    | base => simp [C]
    | succ t ht ih =>
      have h := steps t ht
      have hide : err (t+1)=err t+(2*((w (t+1)).2-(w t).2)-((w (t+1)).1-(w t).1)) := by
        dsimp [err]; ring
      rw [hide]
      linarith only [abs_add_le (err t) (2*((w (t+1)).2-(w t).2)-((w (t+1)).1-(w t).1)),h,ih]
  have hlim := first_entry_diverges hα hε K hη hinfty
  have late := (tendsto_atTop.1 hlim) (C/δ^2+1)
  filter_upwards [late,eventually_ge_atTop N] with t ht htN
  change C/δ^2+1 ≤ (w t).1 at ht
  have hlarge := (div_lt_iff₀ (sq_pos_of_pos hδ)).1 (show C/δ^2 < (w t).1 by linarith)
  have hw : 0 < (w t).1 := by linarith [div_nonneg hC (sq_nonneg δ)]
  obtain ⟨_,hn⟩ := diagonal_nonneg hα hε K hη t
  change 0 ≤ (w t).2 at hn
  have hnorm := (diagonal_nonneg hα hε K hη N).1
  change 0 ≤ (w N).1 at hnorm
  have herr : |err t| ≤ 9*δ^2*(w t).1 := by
    nlinarith only [estimates t htN,hlarge,mul_nonneg (sq_nonneg δ) hnorm]
  have hcoef : 9*δ^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self hδ.le hδ']
  have horder : (w t).2 ≤ (w t).1 := by
    have hh := (abs_le.1 herr).2
    dsimp [err] at hh
    linarith [mul_le_mul_of_nonneg_right hcoef hw.le]
  change |marginFraction (w t)-5/6| ≤ _
  simp only [marginFraction,abs_of_nonneg hw.le,abs_of_nonneg hn,max_eq_left horder]
  have hid : (2*(w t).1+(w t).2)/(3*(w t).1)-5/6 = err t/(6*(w t).1) := by
    dsimp [err]; field_simp; ring
  rw [hid,abs_div,abs_of_pos (show 0<6*(w t).1 by positivity),div_le_iff₀ (by positivity)]
  nlinarith only [herr,mul_nonneg (sq_nonneg δ) hw.le]

/-- On the specified diagonal data the error about five sixths is O(scale⁻²),
with the late-time cutoff allowed to depend on the scale. -/
theorem diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hzero : Tendsto η atTop (𝓝 0)) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |marginFraction (diagRun α ε K η t)-5/6| ≤ C/α^2 := by
  let A := Real.exp (D+1)*(8*v)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2*A^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max (64*v) (4*A))] with α hα
  obtain ⟨h₁,h₂⟩ := max_le_iff.1 hα
  have hα' : 0 < α := by linarith
  let q := 8*v/α
  have hq : 0 < q := div_pos (by positivity) hα'
  have hq' : q ≤ 1/8 := (div_le_iff₀ hα').2 (by linarith)
  have hscale : 8*v ≤ α*q := by dsimp [q]; rw [mul_div_cancel₀ _ hα'.ne']
  have hcap := diagonal_amplification hD hv hα' hε hq hq' hscale hη hzero hinfty hg
  have id : Real.exp (D+1)*q=A/α := by dsimp [A,q]; ring
  rw [id] at hcap
  have ht := margin_from_input hα' hε (div_pos hA hα')
    ((div_le_iff₀ hα').2 (show A ≤ (1/4)*α by linarith)) K hη hinfty hcap
  filter_upwards [ht] with t hh
  convert hh using 1; ring

/-- A single positive scale already contradicts recovery on every real sample. -/
theorem unit_rise_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hzero : Tendsto η atTop (𝓝 0))
    (hinfty : Tendsto (elapsed η) atTop atTop) (hunit : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t => marginFraction (diagRun α ε K η t)) atTop (𝓝 1) := by
  obtain ⟨D,v,hD,hv,hg⟩ := boundedRise_of_unit hη (hzero.eventually_le_const (by norm_num)) hunit
  obtain ⟨C,hC,h⟩ := diagonal_rate hD hv hε hη hzero hinfty hg
  obtain ⟨α,ha,hh⟩ := ((eventually_ge_atTop (12*C+1)).and h).exists
  have hα : 0 < α := by linarith
  refine ⟨α,hα,fun hlim => ?_⟩
  have he := hlim.eventually_const_le (show (23/24:ℝ)<1 by norm_num)
  obtain ⟨t,hm,hd⟩ := (he.and hh).exists
  have hnear := (abs_le.1 hd).2
  have hsq : C/α^2 ≤ 1/12 := (div_le_iff₀ (sq_pos_of_pos hα)).2 (by nlinarith [sq_nonneg (α-1)])
  linarith

end MuonMargin
