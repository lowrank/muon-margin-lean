module

public import MuonMargin.JordanCycle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fixed point and the two-cycle, expansion on their branches, and a
sharper rational enclosure for the mean of the attracting four-cycle. -/

@[expose] public section
namespace MuonMargin
open Set Filter
open scoped Topology

theorem jordan_short_cycles :
    ∃ z ∈ Icc (8680257976/10^10:ℝ) (8680257977/10^10), quintic z = z ∧
    ∃ w ∈ Icc (7092644739/10^10:ℝ) (7092644741/10^10), quintic (quintic w) = w ∧
      quintic w ∈ Icc (110397694/10^8:ℝ) (110397696/10^8) := by
  let f (s : ℝ) := quintic s-s
  let g (s : ℝ) := quintic (quintic s)-s
  have hf : Continuous f := by unfold f quintic; fun_prop
  have hg : Continuous g := by unfold g quintic; fun_prop
  obtain ⟨z,hz,fix⟩ := intermediate_value_Icc' (by norm_num :
      (8680257976/10^10:ℝ) ≤ 8680257977/10^10) hf.continuousOn (show
      (0:ℝ) ∈ Icc (f (8680257977/10^10)) (f (8680257976/10^10)) by
        constructor <;> norm_num [f,quintic,slope])
  obtain ⟨w,hw,cyc⟩ := intermediate_value_Icc' (by norm_num :
      (7092644739/10^10:ℝ) ≤ 7092644741/10^10) hg.continuousOn (show
      (0:ℝ) ∈ Icc (g (7092644741/10^10)) (g (7092644739/10^10)) by
        constructor <;> norm_num [g,quintic,slope])
  have hmap : MapsTo quintic (box (7092644740/10^10) (1/10^10))
      (box (110397695/10^8) (1/10^8)) := by
    apply (quintic_box (D := 2) _ _ _ _ _ _ _).1 <;> norm_num [slope,polynomialQuintic]
  refine ⟨z,hz,sub_eq_zero.mp fix,w,hw,sub_eq_zero.mp cyc,?_⟩
  have hin : w ∈ box (7092644740/10^10) (1/10^10) := by
    constructor <;> linarith only [hw.1,hw.2]
  have hout := hmap hin
  constructor <;> linarith only [hout.1,hout.2]

private noncomputable def derivative (s : ℝ) := (6889:ℝ)/2000-3*(191/40)*s^2+5*(4063/2000)*s^4

private theorem has_derivative (s : ℝ) : HasDerivAt quintic (derivative s) s := by
  unfold quintic derivative slope
  convert (((hasDerivAt_id s).const_mul ((6889:ℝ)/2000)).sub
    ((hasDerivAt_pow 3 s).const_mul ((191:ℝ)/40))).add
    ((hasDerivAt_pow 5 s).const_mul ((4063:ℝ)/2000)) using 1 <;> first | rfl | ring

private theorem derivative_upper {l u s : ℝ} (hl : 0 ≤ l) (hs : s ∈ Icc l u)
    {v : ℝ} (h₁ : derivative l ≤ v) (h₂ : derivative u ≤ v) : derivative s ≤ v := by
  have left := pow_le_pow_left₀ hl hs.1 2
  have right := pow_le_pow_left₀ (hl.trans hs.1) hs.2 2
  by_cases h : 5*(4063/2000:ℝ)*(s^2+l^2)-3*(191/40) ≤ 0
  · unfold derivative at *
    nlinarith only [h₁, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr left) h]
  · have h' : 0 ≤ 5*(4063/2000:ℝ)*(s^2+u^2)-3*(191/40) := by linarith
    unfold derivative at *
    nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr right) h']

private theorem derivative_lower {s : ℝ} (hs : (1102/1000:ℝ) ≤ s) :
    1001/1000 ≤ derivative s := by
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1102/1000) hs 2
  have fac : 0 ≤ 5*(4063/2000:ℝ)*(s^2+(1102/1000:ℝ)^2)-3*(191/40) := by linarith
  unfold derivative
  nlinarith only [mul_nonneg (sub_nonneg.mpr sq) fac]

private theorem real_chord {f d : ℝ → ℝ} {I : Set ℝ} [OrdConnected I]
    (hf : ∀ x ∈ I, HasDerivAt f (d x) x) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ x ∈ I, |f a - f b| = |d x| * |a-b| := by
  have increasing {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (lt : u < v) :
      ∃ x ∈ I, |f v-f u| = |d x| * |v-u| := by
    have incl := I.Icc_subset hu hv
    have cont : ContinuousOn f (Icc u v) := fun t ht ↦ (hf t (incl ht)).continuousAt.continuousWithinAt
    obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f d lt cont
      (fun t ht ↦ hf t (incl (Ioo_subset_Icc_self ht)))
    refine ⟨x,incl (Ioo_subset_Icc_self hx),?_⟩
    rw [← abs_mul,(eq_div_iff (sub_ne_zero.mpr lt.ne')).mp h]
  rcases lt_trichotomy a b with h | rfl | h
  · simpa only [abs_sub_comm (f a) (f b),abs_sub_comm a b] using! increasing ha hb h
  · exact ⟨a,ha,by simp⟩
  · exact increasing hb ha h

private theorem expand_on {l u x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u)
    (bound : ∀ s ∈ Icc l u, 1001/1000 ≤ |derivative s|) :
    1001/1000*dist x y ≤ dist (quintic x) (quintic y) := by
  obtain ⟨s,hs,h⟩ := real_chord (fun s _ ↦ has_derivative s) hx hy
  rw [Real.dist_eq, Real.dist_eq,h]
  exact mul_le_mul_of_nonneg_right (bound _ hs) (abs_nonneg _)

theorem jordan_branch_expansion {l u x y : ℝ}
    (h : (l = 785/1000 ∧ u = 942/1000) ∨ (l = 691/1000 ∧ u = 737/1000) ∨
      (l = 1102/1000 ∧ u = 1128/1000)) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    1001/1000*dist x y ≤ dist (quintic x) (quintic y) := by
  apply expand_on hx hy
  intro s hs
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := derivative_upper (by norm_num) hs (v := -(1001/1000))
      (by norm_num [derivative]) (by norm_num [derivative])
    linarith [neg_le_abs (derivative s)]
  · have h := derivative_upper (by norm_num) hs (v := -(1001/1000))
      (by norm_num [derivative]) (by norm_num [derivative])
    linarith [neg_le_abs (derivative s)]
  · exact (derivative_lower hs.1).trans (le_abs_self _)

private noncomputable def small0 := box (752916213732907/10^15) (1000000/10^15)
private noncomputable def small1 := box (1046907034075856/10^15) (1600000/10^15)
private noncomputable def small2 := box (681919320806214/10^15) (160000/10^15)
private noncomputable def small3 := box (1134267640382532/10^15) (180000/10^15)

private theorem into_small0 : MapsTo quintic small0 small1 := by
  apply (quintic_box (D := 29/20) _ _ _ _ _ _ _).1 <;> norm_num [slope,polynomialQuintic]

private theorem into_small1 : MapsTo quintic small1 small2 := by
  apply (quintic_box (D := 2/25) _ _ _ _ _ _ _).1 <;> norm_num [slope,polynomialQuintic]

private theorem into_small2 : MapsTo quintic small2 small3 := by
  apply (quintic_box (D := 53/50) _ _ _ _ _ _ _).1 <;> norm_num [slope,polynomialQuintic]

private theorem into_small3 : MapsTo quintic small3 small0 := by
  apply (quintic_box (D := 19/10) _ _ _ _ _ _ _).1 <;> norm_num [slope,polynomialQuintic]

theorem jordan_typical_mean_bounds {ξ : ℝ}
    (hlim : ∀ s ∈ Icc (75281621/100000000:ℝ) (75301621/100000000), ∀ i : ℕ,
      Tendsto (fun k : ℕ ↦ fourMean quintic (quintic^[4*k+i] s)) atTop (𝓝 (fourMean quintic ξ))) :
    fourMean quintic ξ ∈ Icc (90400254/10^8:ℝ) (90400257/10^8) := by
  let s : ℝ := 752916213732907/10^15
  have hs : s ∈ small0 := by constructor <;> norm_num [small0,box,s]
  have inv : MapsTo quintic^[4] small0 small0 :=
    into_small3.comp (into_small2.comp (into_small1.comp into_small0))
  have h₀ : s ∈ Icc (75281621/100000000:ℝ) (75301621/100000000) := by constructor <;> norm_num [s]
  apply isClosed_Icc.mem_of_tendsto (hlim s h₀ 0)
  apply Filter.Eventually.of_forall
  intro k
  simp only [Nat.add_zero]
  let v := quintic^[4*k] s
  have hA : v ∈ small0 := by simpa only [v,Function.iterate_mul] using inv.iterate k hs
  have hB := into_small0 hA
  have hC := into_small1 hB
  have hD := into_small2 hC
  change _ ≤ (v+quintic v+quintic (quintic v)+quintic (quintic (quintic v)))/4 ∧
    (v+quintic v+quintic (quintic v)+quintic (quintic (quintic v)))/4 ≤ _
  norm_num [small0,small1,small2,small3,box] at hA hB hC hD
  constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,hC.1,hC.2,hD.1,hD.2]

end MuonMargin
