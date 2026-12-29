module

public import MuonMargin.JordanCycles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four consecutive Jordan responses at nearby positive inputs -/

public section
open Set

namespace MuonMargin

private theorem continuous_quintic' : Continuous quintic := by
  unfold quintic
  fun_prop

/-- Inverse iterates on the branch containing the repelling fixed point. -/
private theorem near_fixed {z : ℝ} (hz : z ∈ Icc (85/100:ℝ) (89/100)) (fix : quintic z = z)
    (k : ℕ) : ∃ y ∈ Icc (85/100:ℝ) (89/100), quintic^[k] y = 87/100 ∧
      dist y z ≤ (1000/1001:ℝ)^k * dist (87/100:ℝ) z := by
  induction k with
  | zero => exact ⟨87/100, by constructor <;> norm_num, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy, hit, bd⟩ := ih
    have rev : y ∈ Icc (quintic (89/100)) (quintic (85/100)) := by
      constructor
      · exact le_trans (by norm_num [quintic, slope]) hy.1
      · exact le_trans hy.2 (by norm_num [quintic, slope])
    obtain ⟨x,hx,hxy⟩ := intermediate_value_Icc' (by norm_num : (85/100:ℝ) ≤ 89/100)
      continuous_quintic'.continuousOn rev
    have inc : Icc (85/100:ℝ) (89/100) ⊆ Icc (785/1000) (942/1000) :=
      Icc_subset_Icc (by norm_num) (by norm_num)
    have h := jordan_branch_expansion (Or.inl ⟨rfl,rfl⟩) (inc hx) (inc hz)
    rw [hxy, fix] at h
    refine ⟨x, hx, by rwa [Function.iterate_succ_apply, hxy], ?_⟩
    rw [pow_succ]
    linarith only [h.trans bd]

private theorem small_chord {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (1/3))
    (hy : y ∈ Icc (0:ℝ) (1/3)) :
    (3/2:ℝ) * |x-y| ≤ |quintic x-quintic y| := by
  let q := slope - (191/40)*(x^2+x*y+y^2) +
    (4063/2000)*(x^4+x^3*y+x^2*y^2+x*y^3+y^4)
  have hf : quintic x - quintic y = q*(x-y) := by unfold q quintic; ring
  have h₁ := mul_le_mul hx.2 hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 1/3)
  have h₂ := mul_le_mul hx.2 hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1/3)
  have h₃ := mul_le_mul hy.2 hy.2 hy.1 (by norm_num : (0:ℝ) ≤ 1/3)
  have x0 := hx.1
  have y0 := hy.1
  have q0 : (0:ℝ) ≤ x^4+x^3*y+x^2*y^2+x*y^3+y^4 := by positivity
  have hq : (3/2:ℝ) ≤ q := by unfold q slope; nlinarith only [h₁,h₂,h₃,q0]
  rw [hf, abs_mul, abs_of_nonneg (le_trans (by norm_num) hq)]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

private theorem low_pair {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) (89/100))
    (hb : b ∈ Ioc (0:ℝ) (89/100)) (j : ℕ) :
    ∃ x ∈ Ioc (0:ℝ) ((2/3:ℝ)^j*a), ∃ y ∈ Ioc (0:ℝ) ((2/3:ℝ)^j*b),
      quintic^[j] x = a ∧ quintic^[j] y = b ∧
      |x-y| ≤ (2/3:ℝ)^j*|a-b| ∧ a ≤ 4^j*x := by
  have root {c : ℝ} (hc : c ∈ Ioc (0:ℝ) (89/100)) :
      ∃ u ∈ Icc (0:ℝ) (1/3), quintic u = c := by
    apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/3) continuous_quintic'.continuousOn
    exact ⟨by simpa [quintic] using hc.1.le, hc.2.trans (by norm_num [quintic,slope])⟩
  have size {u c : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) (huv : quintic u = c) (hc : 0 < c) :
      0 < u ∧ u ≤ (2/3)*c ∧ c ≤ 4*u := by
    have h := small_chord hu (show (0:ℝ) ∈ Icc (0:ℝ) (1/3) by norm_num)
    rw [huv, show quintic 0 = 0 by norm_num [quintic], sub_zero,sub_zero,
      abs_of_nonneg hu.1,abs_of_pos hc] at h
    have up : quintic u ≤ 4*u := by
      have sq := mul_le_mul hu.2 hu.2 hu.1 (by norm_num : (0:ℝ) ≤ 1/3)
      have h3 : 0 ≤ u^3 := pow_nonneg hu.1 _
      have h5 : u^5 ≤ u^3 := by nlinarith only [mul_nonneg h3 (show 0 ≤ 1-u^2 by nlinarith only [sq])]
      unfold quintic slope
      nlinarith only [h5,h3,hu.1]
    rw [huv] at up
    exact ⟨by linarith, by linarith, up⟩
  induction j with
  | zero => exact ⟨a,by simpa using ha.1,b,by simpa using hb.1,rfl,rfl,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨x,hx,y,hy,hxa,hyb,dxy,ax⟩ := ih
    have cut : (2/3:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨u,hu,ux⟩ := root ⟨hx.1, hx.2.trans ((mul_le_of_le_one_left ha.1.le cut).trans ha.2)⟩
    obtain ⟨v,hv,vy⟩ := root ⟨hy.1, hy.2.trans ((mul_le_of_le_one_left hb.1.le cut).trans hb.2)⟩
    obtain ⟨u0,u1,x4⟩ := size hu ux hx.1
    obtain ⟨v0,v1,_⟩ := size hv vy hy.1
    have d := small_chord hu hv
    rw [ux,vy] at d
    simp only [pow_succ]
    refine ⟨u,⟨u0,?_⟩,v,⟨v0,?_⟩,by rwa [Function.iterate_succ_apply,ux],
      by rwa [Function.iterate_succ_apply,vy],?_,?_⟩
    · linarith only [u1,hx.2]
    · linarith only [v1,hy.2]
    · linarith only [d.trans dxy]
    · nlinarith only [ax,mul_le_mul_of_nonneg_left x4 (show 0 ≤ (4:ℝ)^j by positivity)]

/-- Two positive inputs at depth j below the fixed point. Their separation decays
exponentially in the extra count k, yet their four-count means differ by 1/1000. -/
theorem jordan_four_response_sensitivity (j k : ℕ) :
    ∃ x ∈ Ioc (0:ℝ) ((2/3:ℝ)^j), ∃ y ∈ Ioc (0:ℝ) ((2/3:ℝ)^j),
      (86/100:ℝ) ≤ 4^j*x ∧ |x-y| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧
      (1/1000:ℝ) < fourMean quintic (quintic^[j+k] x) -
        fourMean quintic (quintic^[j+k] y) := by
  obtain ⟨z,hz,fix,_⟩ := jordan_short_cycles
  have hz' : z ∈ Icc (85/100:ℝ) (89/100) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨w, hw, kw, dw⟩ := near_fixed hz' fix k
  obtain ⟨x,hx,y,hy,jx,jy,d,ax⟩ := low_pair ⟨by linarith [hz.1], hz'.2⟩
    ⟨by linarith [hw.1], hw.2⟩ j
  have hz_dist : dist (87/100:ℝ) z ≤ 1 := by rw [Real.dist_eq,abs_le]; constructor <;> linarith [hz.1,hz.2]
  have d1 : |z-w| ≤ (1000/1001:ℝ)^k := by
    rw [dist_comm,Real.dist_eq] at dw
    exact dw.trans (mul_le_of_le_one_right (by positivity) hz_dist)
  have bound {a : ℝ} (h : a ≤ 89/100) : (2/3:ℝ)^j*a ≤ (2/3:ℝ)^j :=
    mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨x,⟨hx.1,hx.2.trans (bound hz'.2)⟩,y,⟨hy.1,hy.2.trans (bound hw.2)⟩,
    le_trans (by linarith [hz.1]) ax, d.trans (mul_le_mul_of_nonneg_left d1 (by positivity)), ?_⟩
  rw [Nat.add_comm j k, Function.iterate_add_apply, Function.iterate_add_apply, jx, jy,
    (Function.IsFixedPt.iterate fix k), kw]
  have hzmean : fourMean quintic z = z := by
    simp [fourMean, Function.iterate_succ_apply', fix]
    ring
  rw [hzmean]
  have rat : fourMean quintic (87/100) < (867025:ℝ)/1000000 := by
    norm_num [fourMean,Function.iterate_succ_apply',quintic,slope]
  linarith [hz.1]

end MuonMargin
