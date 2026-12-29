module

public import MuonMargin.Model
public import MuonMargin.Loss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Representing a translated exponential loss by repeating observations -/

public section
open scoped BigOperators
namespace MuonMargin

private theorem sum_on_fibers {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid E] (s : ι → κ) (f : κ → E) :
    ∑ j, f (s j) = ∑ i, (Finset.univ.filter fun j ↦ s j = i).card • f i := by
  rw [← Finset.sum_fiberwise Finset.univ s (fun j ↦ f (s j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

/-- A translated exponential sample whose initial weights are reproduced by
the multiplicities has identical loss and weighted mean at every parameter. -/
theorem repeat_loss_mean {m r n d : ℕ} (A : Fin (n+1) → FMatrix m r)
    (s : Fin (d+1) → Fin (n+1)) (v w : FMatrix m r)
    (count : ∀ i, ((Finset.univ.filter fun j ↦ s j = i).card : ℝ) / (d+1:ℕ) =
      Real.exp (-inner ℝ (A i) v) / (n+1:ℕ)) :
    loss (A ∘ s) 1 w = loss A 1 (v+w) ∧ meanData (A ∘ s) 1 w = meanData A 1 (v+w) := by
  classical
  let e (i : Fin (n+1)) (u : FMatrix m r) := Real.exp (-inner ℝ (A i) u)
  have shift (i : Fin (n+1)) : e i (v+w) = e i v * e i w := by
    simp [e, inner_add_right, Real.exp_add, mul_comm]
  let c (i : Fin (n+1)) : ℝ := (Finset.univ.filter fun j ↦ s j = i).card
  have hn : (0:ℝ) < (n+1:ℕ) := by positivity
  have hd : (0:ℝ) < (d+1:ℕ) := by positivity
  have coeff (i : Fin (n+1)) : c i / (d+1:ℕ) = e i v / (n+1:ℕ) := count i
  have sum_f : ∑ j, e (s j) w = ∑ i, c i * e i w := by
    simpa [c, nsmul_eq_mul] using sum_on_fibers s (fun i ↦ e i w)
  have loss_eq : loss (A ∘ s) 1 w = loss A 1 (v+w) := by
    simp only [loss, Function.comp_apply, neg_mul, one_mul]
    change (∑ j, e (s j) w) / _ = (∑ i, e i (v+w)) / _
    rw [sum_f, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [shift, mul_div_right_comm, coeff, mul_div_right_comm]
  have scale (i : Fin (n+1)) :
      c i * (e i w / ∑ j, e (s j) w) = e i (v+w) / ∑ j, e j (v+w) := by
    have h := loss_eq
    simp only [loss, Function.comp_apply, neg_mul, one_mul] at h
    change (∑ j, e (s j) w) / _ = (∑ j, e j (v+w)) / _ at h
    have cm := (div_eq_div_iff hd.ne' hn.ne').mp (coeff i)
    have sm := (div_eq_div_iff hd.ne' hn.ne').mp h
    have h1 : 0 < ∑ j, e (s j) w := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have h2 : 0 < ∑ j, e j (v+w) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [shift, ← mul_div_assoc, div_eq_div_iff h1.ne' h2.ne']
    apply (mul_left_inj' hn.ne').mp
    linear_combination e i w * (∑ j, e j (v+w)) * cm - e i v * e i w * sm
  refine ⟨loss_eq, ?_⟩
  simp only [meanData, weight, neg_mul, one_mul, Function.comp_apply]
  change (∑ j, (e (s j) w / ∑ k, e (s k) w) • A (s j)) =
    ∑ i, (e i (v+w) / ∑ k, e k (v+w)) • A i
  rw [sum_on_fibers s (fun i ↦ (e i w / ∑ k, e (s k) w) • A i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (fun t : ℝ ↦ t • A i) (scale i)

/-- Repeated observations from zero follow the actual polynomial Muon trajectory
from the translated initialization, with the same stabilizer at every step. -/
theorem polynomialRun_repeat {m r n d : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (s : Fin (d+1) → Fin (n+1)) (v : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ)
    (count : ∀ i, ((Finset.univ.filter fun j ↦ s j = i).card : ℝ) / (d+1:ℕ) =
      Real.exp (-inner ℝ (A i) v) / (n+1:ℕ)) (t : ℕ) :
    v + polynomialRun p (A ∘ s) 0 ε K η t = polynomialRun p A v ε K η t := by
  induction t with
  | zero => simp [polynomialRun]
  | succ t ih =>
    obtain ⟨hl, hm⟩ := repeat_loss_mean A s v (polynomialRun p (A ∘ s) 0 ε K η t) count
    simp only [polynomialRun, polynomialUpdate, hl, hm, ← add_assoc, ih]

end MuonMargin
