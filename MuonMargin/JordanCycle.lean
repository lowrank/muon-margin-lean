module

public import MuonMargin.FourCycle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An attracting orbit of exact period four for Jordan's coefficients -/

@[expose] public section
open Filter
open scoped Topology
namespace MuonMargin

private def box (x r : ℝ) := Set.Icc (x-r) (x+r)

private noncomputable def x₀ : ℝ := 75291621/100000000
private noncomputable def x₁ : ℝ := 104690703/100000000
private noncomputable def x₂ : ℝ := 68191932/100000000
private noncomputable def x₃ : ℝ := 113426764/100000000

private theorem quintic_box {a b c x r y R : ℝ} {D : NNReal} (hr : 0 ≤ r) (hl : 0 ≤ x-r)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd₁ : -(D:ℝ) ≤ a - 3*b*(x+r)^2 + 5*c*(x-r)^4)
    (hd₂ : a - 3*b*(x-r)^2 + 5*c*(x+r)^4 ≤ (D:ℝ))
    (hm : |polynomialQuintic a b c x-y| + (D:ℝ)*r ≤ R) :
    Set.MapsTo (polynomialQuintic a b c) (box x r) (box y R) ∧
      LipschitzOnWith D (polynomialQuintic a b c) (box x r) := by
  let der (s : ℝ) := a-3*b*s^2+5*c*s^4
  have hd (s : ℝ) : HasDerivAt (polynomialQuintic a b c) (der s) s := by
    unfold polynomialQuintic der
    convert (((hasDerivAt_id s).const_mul a).sub (((hasDerivAt_pow 3 s).const_mul b))).add
      ((hasDerivAt_pow 5 s).const_mul c) using 1 <;> first | rfl | ring
  have hLip : LipschitzOnWith D (polynomialQuintic a b c) (box x r) := by
    apply (convex_Icc (x-r) (x+r)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun s _ ↦ (hd s).hasDerivWithinAt)
    intro s hs
    change ‖der s‖ ≤ (D:ℝ)
    rw [Real.norm_eq_abs]
    obtain ⟨lo,hi⟩ := hs
    have hsp := hl.trans lo
    have a₂ := pow_le_pow_left₀ hl lo 2
    have b₂ := pow_le_pow_left₀ hsp hi 2
    have a₄ := pow_le_pow_left₀ hl lo 4
    have b₄ := pow_le_pow_left₀ hsp hi 4
    apply abs_le.mpr
    dsimp [der]
    constructor <;> nlinarith only [hd₁, hd₂, mul_le_mul_of_nonneg_left a₂ hb,
      mul_le_mul_of_nonneg_left b₂ hb, mul_le_mul_of_nonneg_left a₄ hc,
      mul_le_mul_of_nonneg_left b₄ hc]
  refine ⟨?_,hLip⟩
  intro s hs
  have hx : x ∈ box x r := ⟨by linarith, by linarith⟩
  have h := hLip.dist_le_mul s hs x hx
  have hs' : dist s x ≤ r := by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have total := (dist_triangle (polynomialQuintic a b c s) (polynomialQuintic a b c x) y).trans
    (add_le_add (h.trans (mul_le_mul_of_nonneg_left hs' D.2)) le_rfl)
  rw [Real.dist_eq, Real.dist_eq] at total
  have ht := abs_le.mp (total.trans (by linarith : (D:ℝ)*r+|polynomialQuintic a b c x-y| ≤ R))
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem first_box :
    Set.MapsTo quintic (box x₀ (1/10000)) (box x₁ (16/100000)) ∧
      LipschitzOnWith (29/20) quintic (box x₀ (1/10000)) := by
  apply quintic_box <;> norm_num [x₀,x₁,polynomialQuintic,slope]

private theorem second_box :
    Set.MapsTo quintic (box x₁ (16/100000)) (box x₂ (16/1000000)) ∧
      LipschitzOnWith (2/25) quintic (box x₁ (16/100000)) := by
  apply quintic_box <;> norm_num [x₁,x₂,polynomialQuintic,slope]

private theorem third_box :
    Set.MapsTo quintic (box x₂ (16/1000000)) (box x₃ (18/1000000)) ∧
      LipschitzOnWith (53/50) quintic (box x₂ (16/1000000)) := by
  apply quintic_box <;> norm_num [x₂,x₃,polynomialQuintic,slope]

private theorem fourth_box :
    Set.MapsTo quintic (box x₃ (18/1000000)) (box x₀ (1/10000)) ∧
      LipschitzOnWith (19/10) quintic (box x₃ (18/1000000)) := by
  apply quintic_box <;> norm_num [x₃,x₀,polynomialQuintic,slope]

/-- Jordan's actual four-cycle, its mean, and attraction starting in a concrete open
neighborhood. The interval inclusions and the contraction are exact rational inequalities. -/
theorem jordan_four_cycle :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000),
      quintic^[4] ξ = ξ ∧ quintic ξ ≠ ξ ∧ quintic^[2] ξ ≠ ξ ∧
      fourMean quintic ξ ∈ Set.Ioo (903/1000:ℝ) (905/1000) ∧
      ∀ s ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), ∀ i : ℕ,
        Tendsto (fun k : ℕ ↦ fourMean quintic (quintic^[4*k+i] s)) atTop (𝓝 (fourMean quintic ξ)) := by
  have eqI : box x₀ (1/10000) = Set.Icc (75281621/100000000:ℝ) (75301621/100000000) := by
    norm_num [box,x₀]
  obtain ⟨ξ,hξ,hfix,hlim⟩ := contracting_four_return (p := quintic) isClosed_Icc
    (show (box x₀ (1/10000)).Nonempty from ⟨x₀, by constructor <;> norm_num [x₀]⟩)
    first_box.1 second_box.1 third_box.1 fourth_box.1 first_box.2 second_box.2 third_box.2
    fourth_box.2 (by norm_num)
  have h₁ := first_box.1 hξ
  have h₂ := second_box.1 h₁
  have h₃ := third_box.1 h₂
  have av : fourMean quintic ξ ∈ Set.Ioo (903/1000:ℝ) (905/1000) := by
    change 903/1000 < (ξ+quintic ξ+quintic (quintic ξ)+quintic (quintic (quintic ξ)))/4 ∧ _
    change (903/1000:ℝ) < _ ∧ (ξ+quintic ξ+quintic (quintic ξ)+quintic (quintic (quintic ξ)))/4 < 905/1000
    norm_num [box,x₀,x₁,x₂,x₃] at hξ h₁ h₂ h₃
    constructor <;> linarith [hξ.1,hξ.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  refine ⟨ξ,eqI ▸ hξ,hfix,?_,?_,av,fun s hs i ↦ four_phase_mean ?_ hfix (hlim _ (show s ∈ box x₀ (1/10000) by rwa [eqI])) i⟩
  · have lo := h₁.1
    have hi := hξ.2
    norm_num [x₀,x₁] at lo hi
    linarith
  · change quintic (quintic ξ) ≠ ξ
    have hi := h₂.2
    have lo := hξ.1
    norm_num [x₀,x₂] at lo hi
    linarith
  · unfold quintic; fun_prop

end MuonMargin
