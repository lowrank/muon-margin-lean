module

public import MuonMargin.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open scoped BigOperators
namespace MuonMargin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

theorem mass_pos (A : Fin (n+1) → E) (α : ℝ) (w : E) :
    0 < ∑ i, Real.exp (-α*inner ℝ (A i) w) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem loss_pos (A : Fin (n+1) → E) (α : ℝ) (w : E) : 0 < loss A α w :=
  div_pos (mass_pos A α w) (by positivity)

theorem weight_nonneg (A : Fin (n+1) → E) (α : ℝ) (w : E) (i : Fin (n+1)) :
    0 ≤ weight A α w i := div_nonneg (Real.exp_pos _).le (mass_pos A α w).le

theorem sum_weights (A : Fin (n+1) → E) (α : ℝ) (w : E) : ∑ i, weight A α w i = 1 := by
  simp only [weight,← Finset.sum_div,div_self (mass_pos A α w).ne']

theorem mean_upper {A : Fin (n+1) → E} {R : ℝ} (hR : ∀ i, ‖A i‖ ≤ R) (α : ℝ) (w : E) :
    ‖meanData A α w‖ ≤ R := calc
  _ ≤ ∑ i, ‖weight A α w i • A i‖ := norm_sum_le _ _
  _ ≤ ∑ i, weight A α w i*R := by
    apply Finset.sum_le_sum; intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hR i) (weight_nonneg _ _ _ _)
  _ = R := by rw [← Finset.sum_mul,sum_weights,one_mul]

theorem mean_lower {A : Fin (n+1) → E} {u : E} {g : ℝ} (h : MaxMargin A u g)
    (α : ℝ) (w : E) : g ≤ ‖meanData A α w‖ := by
  have lower : g ≤ inner ℝ (meanData A α w) u := calc
    g = ∑ i, weight A α w i*g := by rw [← Finset.sum_mul,sum_weights,one_mul]
    _ ≤ ∑ i, weight A α w i*inner ℝ (A i) u := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (h.2.2.1 i) (weight_nonneg _ _ _ _))
    _ = _ := by simp only [meanData,sum_inner,real_inner_smul_left]
  simpa [h.2.1] using lower.trans (real_inner_le_norm _ _)

theorem individual_score {A : Fin (n+1) → E} {α : ℝ} (w : E) (i : Fin (n+1)) :
    -Real.log (n+1:ℕ)-Real.log (loss A α w) ≤ α*inner ℝ (A i) w := by
  have h : Real.exp (-α*inner ℝ (A i) w) ≤ ∑ j, Real.exp (-α*inner ℝ (A j) w) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos (-α*inner ℝ (A j) w)).le) (Finset.mem_univ i)
  have hh := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at hh
  rw [loss,Real.log_div (mass_pos _ _ _).ne' (by positivity)]
  linarith

theorem loss_ratio (A : Fin (n+1) → E) (α η : ℝ) (w d : E) :
    loss A α (w+η • d)/loss A α w = ∑ i, weight A α w i*Real.exp (-α*η*inner ℝ (A i) d) := by
  let Z := ∑ j, Real.exp (-α*inner ℝ (A j) w)
  have hz : 0 < Z := mass_pos _ _ _
  have hn : (0:ℝ) < (n+1:ℕ) := by positivity
  have ident (i : Fin (n+1)) : Real.exp (-α*inner ℝ (A i) (w+η • d)) =
      Real.exp (-α*inner ℝ (A i) w)*Real.exp (-α*η*inner ℝ (A i) d) := by
    rw [← Real.exp_add,inner_add_right,real_inner_smul_right]
    congr 1; ring
  have hid (i : Fin (n+1)) : weight A α w i*Real.exp (-α*η*inner ℝ (A i) d) =
      (Real.exp (-α*inner ℝ (A i) w)*Real.exp (-α*η*inner ℝ (A i) d))/Z := by
    dsimp [weight,Z]; ring
  simp_rw [hid]
  rw [← Finset.sum_div]
  unfold loss
  simp_rw [ident]
  change _ / _ / (Z / _) = _ / Z
  field_simp

/-- A Taylor bound for the finite log-sum-exp on a small step. -/
theorem logloss_step {A : Fin (n+1) → E} {R α η : ℝ} (w d : E)
    (hR : ∀ i, ‖A i‖ ≤ R) (hα : 0 ≤ α) (hη : 0 ≤ η) (hsmall : α*η*R*‖d‖ ≤ 1) :
    Real.log (loss A α (w+η • d))-Real.log (loss A α w) ≤
      -α*η*inner ℝ (meanData A α w) d + (α*η*R*‖d‖)^2 := by
  let M := α*η*R*‖d‖
  let x i := -α*η*inner ℝ (A i) d
  have hnonR := (norm_nonneg (A 0)).trans (hR 0)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have bound (i : Fin (n+1)) : Real.exp (x i) ≤ 1+x i+M^2 := by
    have hi : |x i| ≤ M := by
      dsimp [x,M]
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hα,abs_of_nonneg hη]
      calc
        _ ≤ α*η*(‖A i‖*‖d‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg hα hη)
        _ ≤ α*η*(R*‖d‖) := by gcongr; exact hR i
        _ = _ := by ring
    have h₁ := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hi.trans hsmall))).2
    have h₂ := mul_self_le_mul_self (abs_nonneg (x i)) hi
    rw [← sq, sq_abs] at h₂
    nlinarith only [h₁,h₂]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (bound i) (weight_nonneg A α w i))
  have hsum : (∑ i, weight A α w i*(1+x i+M^2)) =
      1+(-α*η*inner ℝ (meanData A α w) d)+M^2 := by
    simp_rw [mul_add,mul_one,Finset.sum_add_distrib]
    rw [sum_weights,← Finset.sum_mul,sum_weights,one_mul]
    simp only [meanData,sum_inner,real_inner_smul_left,x]
    rw [Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum] at hs
  rw [← Real.log_div (loss_pos _ _ _).ne' (loss_pos _ _ _).ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos (loss_pos A α (w+η • d)) (loss_pos A α w))
  rw [loss_ratio] at hlog ⊢
  change _ ≤ _ at hlog
  linarith only [hlog,hs]

end MuonMargin
