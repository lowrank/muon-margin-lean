module

public import MuonMargin.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The limiting drift for unequal frequencies of the four inner counts -/

public section
open scoped BigOperators
namespace MuonMargin

/-- Pairing with a translate that interchanges two positive responses gives
a strict sign as soon as one pair differs. This applies to a four-cycle
also when the shift has order four but the responses have period two. -/
theorem residue_drift {ι : Type*} [Fintype ι] (τ : Equiv.Perm ι) (g : ι → ℝ)
    (pos : ∀ i, 0 < g i) (period : ∀ i, g (τ (τ i)) = g i)
    (diff : ∃ i, g (τ i) ≠ g i) (c : ℝ) (hc : 1 < c) :
    (2 * ∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) =
      (1-c) * ∑ i, (g (τ i)-g i)^2/((g i+c*g (τ i))*(g (τ i)+c*g i)) ∧
    (∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) < 0 := by
  classical
  let a (i : ι) := (g (τ i)-g i)/(g i+c*g (τ i))
  let b (i : ι) := (g (τ i)-g i)^2/((g i+c*g (τ i))*(g (τ i)+c*g i))
  have cp : 0 < c := lt_trans zero_lt_one hc
  have denom (i j : ι) : 0 < g i+c*g j := add_pos (pos i) (mul_pos cp (pos j))
  have pair (i : ι) : a i+a (τ i) = (1-c)*b i := by
    dsimp [a,b]
    rw [period]
    rw [div_add_div _ _ (denom i (τ i)).ne' (denom (τ i) i).ne', ← mul_div_assoc]
    congr 1
    ring
  have sums : 2*(∑ i, a i) = (1-c)*∑ i, b i := calc
    2*(∑ i, a i) = (∑ i, a i) + ∑ i, a (τ i) := by rw [Equiv.sum_comp τ a, two_mul]
    _ = ∑ i, (a i+a (τ i)) := Finset.sum_add_distrib.symm
    _ = ∑ i, (1-c)*b i := Finset.sum_congr rfl (fun i _ => pair i)
    _ = (1-c)*∑ i, b i := (Finset.mul_sum _ _ _).symm
  have nonneg (i : ι) : 0 ≤ b i := div_nonneg (sq_nonneg _) (mul_pos (denom _ _) (denom _ _)).le
  obtain ⟨i,hi⟩ := diff
  have strict : 0 < b i := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
    (mul_pos (denom _ _) (denom _ _))
  have sb : 0 < ∑ i, b i := Finset.sum_pos' (fun j _ => nonneg j) ⟨i,Finset.mem_univ _,strict⟩
  exact ⟨sums,show (∑ i, a i) < 0 by linarith only [sums,mul_neg_of_neg_of_pos (sub_neg.mpr hc) sb]⟩

end MuonMargin
