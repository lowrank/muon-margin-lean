module

public import MuonMargin.Model
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds on all finite iterates of the original Muon quintic -/

public section

namespace MuonMargin

theorem slope_bounds : 3 < slope ∧ slope < 4 := by norm_num [slope]

private def bern (a b c d e f t : ℝ) : ℝ :=
  a * (1-t)^5 + b * (5*t*(1-t)^4) + c * (10*t^2*(1-t)^3) +
  d * (10*t^3*(1-t)^2) + e * (5*t^4*(1-t)) + f * t^5

private theorem bern_mono (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {a b c d e f A B C D E F : ℝ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (hd : d ≤ D) (he : e ≤ E) (hf : f ≤ F) :
    bern a b c d e f t ≤ bern A B C D E F t := by
  have : 0 ≤ 1-t := by linarith
  unfold bern
  gcongr

private theorem bern_bounds {t l h a b c d e f : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : l ≤ a ∧ l ≤ b ∧ l ≤ c ∧ l ≤ d ∧ l ≤ e ∧ l ≤ f)
    (h₂ : a ≤ h ∧ b ≤ h ∧ c ≤ h ∧ d ≤ h ∧ e ≤ h ∧ f ≤ h) :
    l ≤ bern a b c d e f t ∧ bern a b c d e f t ≤ h := by
  obtain ⟨l₁,l₂,l₃,l₄,l₅,l₆⟩ := h₁
  obtain ⟨u₁,u₂,u₃,u₄,u₅,u₆⟩ := h₂
  have lower := bern_mono t ht ht' l₁ l₂ l₃ l₄ l₅ l₆
  have upper := bern_mono t ht ht' u₁ u₂ u₃ u₄ u₅ u₆
  have flat (z : ℝ) : bern z z z z z z t = z := by unfold bern; ring
  exact ⟨(flat l) ▸ lower, (flat h) ▸ upper⟩

private theorem interval0 (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ (1/4)) :
    0 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  have identity : quintic s =
      bern 0 (6889/40000) (6889/20000)
        (325897/640000) (105449/160000) (1614847/2048000) (4*s-0) := by
    unfold quintic slope bern
    ring
  rw [identity]
  apply bern_bounds <;> first | linarith | norm_num

private theorem interval1 (s : ℝ) (hs : (1/4) ≤ s) (ht : s ≤ (1/2)) :
    0 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  have identity : quintic s =
      bern (1614847/2048000) (4699867/5120000) (2629087/2560000)
        (1420999/1280000) (744931/640000) (76087/64000) (4*s-1) := by
    unfold quintic slope bern
    ring
  rw [identity]
  apply bern_bounds <;> first | linarith | norm_num

private theorem interval2 (s : ℝ) (hs : (1/2) ≤ s) (ht : s ≤ (3/4)) :
    1/2 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  have identity : quintic s =
      bern (76087/64000) (776809/640000) (1548511/1280000)
        (3014053/2560000) (5739403/5120000) (2152461/2048000) (4*s-2) := by
    unfold quintic slope bern
    ring
  rw [identity]
  apply bern_bounds <;> first | linarith | norm_num

private theorem interval3 (s : ℝ) (hs : (3/4) ≤ s) (ht : s ≤ 1) :
    1/2 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  have identity : quintic s =
      bern (2152461/2048000) (2511451/2560000) (143597/160000)
        (64859/80000) (14743/20000) (701/1000) (4*s-3) := by
    unfold quintic slope bern
    ring
  rw [identity]
  apply bern_bounds <;> first | linarith | norm_num

private theorem interval4 (s : ℝ) (hs : 1 ≤ s) (ht : s ≤ (5/4)) :
    1/2 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  have identity : quintic s =
      bern (701/1000) (13297/20000) (53291/80000)
        (116663/160000) (2268379/2560000) (482959/409600) (4*s-4) := by
    unfold quintic slope bern
    ring
  rw [identity]
  apply bern_bounds <;> first | linarith | norm_num

private theorem core_bounds {s : ℝ} (hs : 1/2 ≤ s) (ht : s ≤ 5/4) :
    1/2 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  by_cases h₁ : s ≤ 3/4
  · exact interval2 s hs h₁
  by_cases h₂ : s ≤ 1
  · exact interval3 s (le_of_not_ge h₁) h₂
  exact interval4 s (le_of_not_ge h₂) ht

theorem quintic_range {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 5/4) :
    0 ≤ quintic s ∧ quintic s ≤ 5/4 := by
  by_cases h₁ : s ≤ 1/4
  · exact interval0 s hs h₁
  by_cases h₂ : s ≤ 1/2
  · exact interval1 s (le_of_not_ge h₁) h₂
  obtain ⟨h,h'⟩ := core_bounds (le_of_not_ge h₂) ht
  exact ⟨by linarith, h'⟩

private theorem quintic_lower {s : ℝ} (h : 0 ≤ s) : slope*s-5*s^3 ≤ quintic s := by
  unfold quintic
  nlinarith only [pow_nonneg h 3, pow_nonneg h 5]

private theorem quintic_upper {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 5/4) : quintic s ≤ slope*s := by
  have sq := mul_self_le_mul_self h h'
  have hcoef : 0 ≤ 191/40 - (4063/2000)*s^2 := by nlinarith
  unfold quintic
  nlinarith only [mul_nonneg (pow_nonneg h 3) hcoef]

private theorem small_grows {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1/2) : 2*s ≤ quintic s := by
  have sq := mul_self_le_mul_self h h'
  have hcoef : 0 ≤ slope - 2 - 5*s^2 := by unfold slope; nlinarith
  nlinarith only [quintic_lower h, mul_nonneg h hcoef]

/-- Lower Taylor bound, linear upper bound, and invariant interval, at every depth. -/
theorem response_bounds (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ response k s ∧ response k s ≤ 5/4 ∧ response k s ≤ slope^k*s ∧
      slope^k*s-(slope^k*s)^3 ≤ response k s := by
  induction k with
  | zero =>
    simp only [response, pow_zero, one_mul]
    exact ⟨hs, by linarith, le_rfl, by nlinarith only [pow_nonneg hs 3]⟩
  | succ k ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    have hl : 0 ≤ slope := (by norm_num [slope])
    have hcube : (response k s)^3 ≤ (slope^k*s)^3 := by gcongr
    have hbig : 0 ≤ slope^3-slope-5 := by norm_num [slope]
    have hx : 0 ≤ slope^k*s := by positivity
    obtain ⟨hp,hp'⟩ := quintic_range h₁ h₂
    change 0 ≤ quintic (response k s) ∧ _
    refine ⟨hp, hp', ?_, ?_⟩
    · calc
        quintic (response k s) ≤ slope * response k s := quintic_upper h₁ h₂
        _ ≤ slope*(slope^k*s) := mul_le_mul_of_nonneg_left h₃ hl
        _ = slope^(k+1)*s := by ring
    · change _ ≤ quintic (response k s)
      rw [pow_succ]
      nlinarith only [quintic_lower h₁, mul_le_mul_of_nonneg_left h₄ hl, hcube,
        mul_nonneg hbig (pow_nonneg hx 3)]

/-- Once the linear amplification reaches a small threshold, the response is bounded below. -/
theorem response_threshold (k : ℕ) {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hx : b ≤ slope^k*s) : b/2 ≤ response k s := by
  induction k with
  | zero => simp only [pow_zero, one_mul] at hx; change _ ≤ s; linarith
  | succ k ih =>
    obtain ⟨h₁,h₂,_,_⟩ := response_bounds k hs hs'
    by_cases hprev : b ≤ slope^k*s
    · have hlow := ih hprev
      change _ ≤ quintic (response k s)
      by_cases hsmall : response k s ≤ 1/2
      · linarith [small_grows h₁ hsmall]
      · linarith [(core_bounds (le_of_not_ge hsmall) h₂).1]
    · have hl := slope_bounds
      have hpos : 0 ≤ slope := by linarith
      have ht : slope^(k+1)*s ≤ 1/2 := calc
        _ = slope*(slope^k*s) := by ring
        _ ≤ slope*b := mul_le_mul_of_nonneg_left (le_of_not_ge hprev) hpos
        _ ≤ 4*b := mul_le_mul_of_nonneg_right hl.2.le hb.le
        _ ≤ 1/2 := by linarith
      have h₀ : 0 ≤ slope^(k+1)*s := by positivity
      have hsquare := mul_self_le_mul_self h₀ ht
      have hcoef : 0 ≤ 1/2 - (slope^(k+1)*s)^2 := by nlinarith
      nlinarith only [(response_bounds (k+1) hs hs').2.2.2, hx, mul_nonneg h₀ hcoef]

end MuonMargin
