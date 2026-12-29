module

public import MuonMargin.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open scoped BigOperators
namespace MuonMargin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℕ}

theorem response_zero (k : ℕ) : response k 0 = 0 := by
  induction k with | zero => rfl | succ k ih => simp [response,ih,quintic]

theorem inner_part (P : Components E r) (z : E) (j : Fin r) :
    inner ℝ z (P.part z j) = ‖P.part z j‖^2 := by
  calc
    _ = inner ℝ (∑ i, P.part z i) (P.part z j) := congrArg (fun x => inner ℝ x _) (P.reconstruct z).symm
    _ = inner ℝ (P.part z j) (P.part z j) := by
      rw [sum_inner]; apply Finset.sum_eq_single j
      · exact fun i _ h => P.orthogonal z i j h
      · simp
    _ = _ := real_inner_self_eq_norm_sq _

theorem part_le (P : Components E r) (z : E) (j : Fin r) : ‖P.part z j‖ ≤ ‖z‖ := by
  have hh := real_inner_le_norm z (P.part z j)
  rw [inner_part] at hh
  nlinarith [norm_nonneg (P.part z j),norm_nonneg z,sq_nonneg (‖P.part z j‖-‖z‖)]

theorem large_part (P : Components E (r+1)) (z : E) :
    ∃ j, ‖z‖/(r+1:ℕ) ≤ ‖P.part z j‖ := by
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
    (fun i _ => h i)
  have hd : (0:ℝ) < (r+1:ℕ) := by positivity
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [mul_div_cancel₀ _ hd.ne'] at hsum
  have hh := norm_sum_le (s:=Finset.univ) (f:=P.part z)
  rw [P.reconstruct] at hh
  linarith

theorem inner_direction (P : Components E r) (z : E) (k : ℕ) (a : ℝ) :
    inner ℝ z (direction P k a z) = ∑ j, response k (a*‖P.part z j‖)*‖P.part z j‖ := by
  unfold direction
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right,inner_part]
  by_cases h : ‖P.part z j‖=0
  · simp [h]
  · field_simp

theorem direction_bound (P : Components E r) (z : E) (k : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hn : a*‖z‖ ≤ 1) : ‖direction P k a z‖ ≤ r*(5/4:ℝ) := by
  unfold direction
  calc
    _ ≤ ∑ j, ‖(response k (a*‖P.part z j‖)/‖P.part z j‖) • P.part z j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin r, (5/4:ℝ) := by
      apply Finset.sum_le_sum; intro j _
      have hresp := response_bounds k (mul_nonneg ha (norm_nonneg _))
        ((mul_le_mul_of_nonneg_left (part_le P z j) ha).trans hn)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hresp.1 (norm_nonneg _))]
      by_cases h : ‖P.part z j‖=0
      · simp [h]; norm_num
      · rw [div_mul_cancel₀ _ h]
        exact hresp.2.1
    _ = _ := by simp

/-- Global nonnegative pairing, with a lower bound from each individual singular component. -/
theorem direction_pair (P : Components E r) (z : E) (k : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hn : a*‖z‖ ≤ 1) (j : Fin r) :
    response k (a*‖P.part z j‖)*‖P.part z j‖ ≤ inner ℝ z (direction P k a z) := by
  rw [inner_direction]
  apply Finset.single_le_sum (fun i _ => mul_nonneg
    (response_bounds k (mul_nonneg ha (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left (part_le P z i) ha).trans hn)).1 (norm_nonneg _))
    (Finset.mem_univ j)

/-- All singular responses are within cubic error of their common linearization. -/
theorem direction_linearization (P : Components E r) (z : E) (k : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hn : a*‖z‖ ≤ 1) :
    ‖direction P k a z - (slope^k*a) • z‖ ≤ r*(slope^k*a*‖z‖)^3 := by
  let c := slope^k*a
  have hc : 0 ≤ c := mul_nonneg (pow_nonneg (by norm_num [slope]) _) ha
  have hid : direction P k a z - c • z =
      ∑ j, (response k (a*‖P.part z j‖)/‖P.part z j‖-c) • P.part z j := by
    unfold direction
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,P.reconstruct]
  rw [show slope^k*a=c by rfl,hid]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin r,(c*‖z‖)^3 := by
      apply Finset.sum_le_sum; intro j _
      let σ := ‖P.part z j‖
      have hs : 0 ≤ σ := norm_nonneg _
      have hr := response_bounds k (mul_nonneg ha hs)
        ((mul_le_mul_of_nonneg_left (part_le P z j) ha).trans hn)
      have id : slope^k*(a*σ)=c*σ := by dsimp [c]; ring
      rw [id] at hr
      change ‖(response k (a*σ)/σ-c) • P.part z j‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs]
      change |response k (a*σ)/σ-c| * σ ≤ _
      by_cases hz : σ=0
      · rw [hz,mul_zero]; positivity
      · have hp := lt_of_le_of_ne hs (Ne.symm hz)
        rw [abs_of_nonpos (sub_nonpos.2 ((div_le_iff₀ hp).2 hr.2.2.1))]
        have hm := div_mul_cancel₀ (response k (a*σ)) hz
        have hpow : (c*σ)^3 ≤ (c*‖z‖)^3 := by
          gcongr; exact part_le P z j
        linarith only [hm,hr.2.2.2,hpow]
    _ = _ := by simp

end MuonMargin
