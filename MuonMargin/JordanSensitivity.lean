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
    {v : ℝ} (hv : v ∈ Icc (85/100:ℝ) (89/100))
    (k : ℕ) : ∃ y ∈ Icc (85/100:ℝ) (89/100), quintic^[k] y = v ∧
      dist y z ≤ (1000/1001:ℝ)^k * dist v z := by
  induction k with
  | zero => exact ⟨v,hv,rfl,by simp⟩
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

private theorem low_root {c : ℝ} (hc : c ∈ Ioc (0:ℝ) (89/100)) :
    ∃ u ∈ Icc (0:ℝ) (1/3), quintic u = c := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/3) continuous_quintic'.continuousOn
  exact ⟨by simpa [quintic] using hc.1.le, hc.2.trans (by norm_num [quintic,slope])⟩

private theorem low_size {u c : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) (huv : quintic u = c) (hc : 0 < c) :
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

private theorem low_pair {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) (89/100))
    (hb : b ∈ Ioc (0:ℝ) (89/100)) (j : ℕ) :
    ∃ x ∈ Ioc (0:ℝ) ((2/3:ℝ)^j*a), ∃ y ∈ Ioc (0:ℝ) ((2/3:ℝ)^j*b),
      quintic^[j] x = a ∧ quintic^[j] y = b ∧
      |x-y| ≤ (2/3:ℝ)^j*|a-b| ∧ a ≤ 4^j*x := by
  induction j with
  | zero => exact ⟨a,by simpa using ha.1,b,by simpa using hb.1,rfl,rfl,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨x,hx,y,hy,hxa,hyb,dxy,ax⟩ := ih
    have cut : (2/3:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨u,hu,ux⟩ := low_root ⟨hx.1, hx.2.trans ((mul_le_of_le_one_left ha.1.le cut).trans ha.2)⟩
    obtain ⟨v,hv,vy⟩ := low_root ⟨hy.1, hy.2.trans ((mul_le_of_le_one_left hb.1.le cut).trans hb.2)⟩
    obtain ⟨u0,u1,x4⟩ := low_size hu ux hx.1
    obtain ⟨v0,v1,_⟩ := low_size hv vy hy.1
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
  obtain ⟨w, hw, kw, dw⟩ := near_fixed hz' fix (show (87/100:ℝ) ∈ Icc (85/100) (89/100) by norm_num) k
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

private theorem six_cover :
    Icc (687/1000:ℝ) (1110/1000) ⊆ quintic^[6] '' Icc (85/100) (89/100) := by
  have step {l r a b : ℝ} (lr : l ≤ r) (lo : quintic r ≤ a) (hi : b ≤ quintic l) :
      Icc a b ⊆ quintic '' Icc l r :=
    (Icc_subset_Icc lo hi).trans (intermediate_value_Icc' lr continuous_quintic'.continuousOn)
  have extend {j : ℕ} {l r a b : ℝ}
      (h : Icc l r ⊆ quintic^[j] '' Icc (85/100) (89/100))
      (h' : Icc a b ⊆ quintic '' Icc l r) :
      Icc a b ⊆ quintic^[j+1] '' Icc (85/100) (89/100) := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := h' hv
    obtain ⟨x,hx,rfl⟩ := h hb
    exact ⟨x,hx,Function.iterate_succ_apply' ..⟩
  have h0 : Icc (85/100:ℝ) (89/100) ⊆ quintic^[0] '' Icc (85/100) (89/100) := by simp
  have h1 := extend h0 (a := 834/1000) (b := 896/1000) (step (by norm_num) (by norm_num [quintic, slope]) (by norm_num [quintic, slope]))
  have h2 := extend h1 (a := 825/1000) (b := 922/1000) (step (by norm_num) (by norm_num [quintic, slope]) (by norm_num [quintic, slope]))
  have h3 := extend h2 (a := 787/1000) (b := 936/1000) (step (by norm_num) (by norm_num [quintic, slope]) (by norm_num [quintic, slope]))
  have h4 := extend h3 (a := 768/1000) (b := 996/1000) (step (by norm_num) (by norm_num [quintic, slope]) (by norm_num [quintic, slope]))
  have h5 := extend h4 (a := 704/1000) (b := 1025/1000) (step (by norm_num) (by norm_num [quintic, slope]) (by norm_num [quintic, slope]))
  have h6 := extend h5 (a := 687/1000) (b := 1110/1000) (step (by norm_num) (by norm_num [quintic, slope]) (by norm_num [quintic, slope]))
  exact h6

/-- The same preimage of the repelling fixed point can be used as the centre
for every response in the whole interval after six further iterates. -/
theorem jordan_interval_control {z : ℝ} (hz : z ∈ Icc (85/100:ℝ) (89/100))
    (fix : quintic z = z) (j k : ℕ) :
    ∃ q ∈ Ioc (0:ℝ) ((2/3:ℝ)^j), quintic^[j] q = z ∧ z ≤ 4^j*q ∧
      ∀ v ∈ Icc (687/1000:ℝ) (1110/1000), ∃ y ∈ Ioc (0:ℝ) ((2/3:ℝ)^j),
        |y-q| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧ quintic^[j+k+6] y = v := by
  classical
  let G (c : ℝ) := if h : c ∈ Ioc (0:ℝ) (89/100) then (low_root h).choose else 0
  have branch {c : ℝ} (hc : c ∈ Ioc (0:ℝ) (89/100)) :
      G c ∈ Icc (0:ℝ) (1/3) ∧ quintic (G c) = c := by
    simpa only [G, dite_eq_left hc] using (low_root hc).choose_spec
  have bounds (l : ℕ) {c : ℝ} (hc : c ∈ Ioc (0:ℝ) (89/100)) :
      G^[l] c ∈ Ioc (0:ℝ) ((2/3:ℝ)^l*c) ∧ G^[l] c ∈ Ioc (0:ℝ) (89/100) ∧
        quintic^[l] (G^[l] c) = c ∧ c ≤ 4^l * G^[l] c := by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
      obtain ⟨h,b,hit,sz⟩ := ih
      obtain ⟨hb,eq⟩ := branch b
      obtain ⟨pos,ub,lb⟩ := low_size hb eq b.1
      rw [Function.iterate_succ_apply' G, pow_succ', pow_succ']
      refine ⟨⟨pos,?_⟩,⟨pos, hb.2.trans (by norm_num)⟩,?_,?_⟩
      · nlinarith only [h.2,ub]
      · rwa [Function.iterate_succ_apply,eq]
      · nlinarith only [sz,mul_le_mul_of_nonneg_left lb (show 0 ≤ (4:ℝ)^l by positivity)]
  have chord (l : ℕ) {a b : ℝ} (ha : a ∈ Ioc (0:ℝ) (89/100)) (hb : b ∈ Ioc (0:ℝ) (89/100)) :
      |G^[l] a-G^[l] b| ≤ (2/3:ℝ)^l*|a-b| := by
    induction l with
    | zero => simp
    | succ l ih =>
      obtain ⟨xa,ae⟩ := branch (bounds l ha).2.1
      obtain ⟨xb,be⟩ := branch (bounds l hb).2.1
      have c := small_chord xa xb
      rw [ae,be] at c
      simp only [Function.iterate_succ_apply' G,pow_succ']
      linarith only [c.trans ih]
  have loose {c : ℝ} (hc : c ∈ Icc (85/100:ℝ) (89/100)) :
      G^[j] c ∈ Ioc (0:ℝ) ((2/3:ℝ)^j) := by
    have b := (bounds j (show c ∈ Ioc (0:ℝ) (89/100) from ⟨by linarith [hc.1],hc.2⟩)).1
    exact ⟨b.1,b.2.trans (mul_le_of_le_one_right (by positivity) (by linarith [hc.2]))⟩
  have hz' : z ∈ Ioc (0:ℝ) (89/100) := ⟨by linarith [hz.1],hz.2⟩
  refine ⟨G^[j] z,loose hz,(bounds j hz').2.2.1,(bounds j hz').2.2.2,?_⟩
  intro v hv
  obtain ⟨w,hw,hit⟩ := six_cover hv
  obtain ⟨a,ha,ka,bd⟩ := near_fixed hz fix hw k
  have ha' : a ∈ Ioc (0:ℝ) (89/100) := ⟨by linarith [ha.1],ha.2⟩
  have dw : dist w z ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hw.1,hw.2,hz.1,hz.2]
  have ds : |a-z| ≤ (1000/1001:ℝ)^k := by
    rw [← Real.dist_eq]
    exact bd.trans (mul_le_of_le_one_right (by positivity) dw)
  refine ⟨G^[j] a,loose ha,(chord j ha' hz').trans (mul_le_mul_of_nonneg_left ds (by positivity)),?_⟩
  rw [show j+k+6 = 6+(k+j) by omega, Function.iterate_add_apply,Function.iterate_add_apply,
    (bounds j ha').2.2.1,ka,hit]

end MuonMargin
