module

public import MuonMargin.MeanError
import Mathlib.Tactic.Linarith

/-! # Common count lists and positive padding -/

@[expose] public section
open Set Filter Polynomial
open scoped Topology
namespace MuonMargin

/-- P preliminary slots of count b, followed by one slot for each candidate count. -/
def wordCount (b P j : ℕ) := if j < P then b else max b (j-P)

noncomputable def wordStep (P N i : ℕ) (u h ξ : ℝ) (j : ℕ) :=
  if j < N then u/(N:ℝ) else if j = P+i then h else ξ

theorem wordCount_ge (b P j : ℕ) : b ≤ wordCount b P j := by
  unfold wordCount; split <;> simp

theorem wordStep_pos {P N i j : ℕ} {u h ξ : ℝ} (hu : 0 < u) (hp : 0 < h)
    (hx : 0 < ξ) (hn : 0 < N) : 0 < wordStep P N i u h ξ j := by
  unfold wordStep; split
  · exact div_pos hu (Nat.cast_pos.mpr hn)
  · split <;> assumption

/-- The mass of a complete word, including its single active count. -/
theorem word_mass {P N i l : ℕ} {u h ξ : ℝ} (np : N ≤ P) (il : P+i < l) (hn : 0 < N)
    (hx : 0 ≤ ξ) (hu : 0 ≤ u) :
    h ≤ elapsed (wordStep P N i u h ξ) l ∧
      elapsed (wordStep P N i u h ξ) l ≤ u+h+l*ξ := by
  classical
  have eq (j) : wordStep P N i u h ξ j =
    (if j < N then u/(N:ℝ) else 0) + (if j = P+i then h else 0) +
      (if N ≤ j ∧ j ≠ P+i then ξ else 0) := by
    by_cases ha : j<N
    · simp [wordStep,ha,show j≠P+i by omega,show ¬N≤j by omega]
    · by_cases hb : j=P+i
      · subst j; simp [wordStep,ha]
      · simp [wordStep,ha,hb,Nat.le_of_not_gt ha]
  have Nl : N ≤ l := by omega
  have prelim : (∑ j ∈ Finset.range l, if j < N then u/(N:ℝ) else 0) = u := by
    rw [← Finset.sum_filter]
    have seteq : (Finset.range l).filter (fun j ↦ j < N) = Finset.range N := by ext j; simp; omega
    rw [seteq]; simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; field_simp [ne_of_gt (Nat.cast_pos (α:=ℝ).mpr hn)]
  have main : (∑ j ∈ Finset.range l, if j=P+i then h else 0) = h := by simp [Finset.mem_range.mpr il]
  have lower : 0 ≤ ∑ j ∈ Finset.range l, if N≤j ∧ j≠P+i then ξ else 0 :=
    Finset.sum_nonneg (fun j _ ↦ by split <;> positivity)
  have upper : (∑ j ∈ Finset.range l, if N≤j ∧ j≠P+i then ξ else 0) ≤ (l:ℝ)*ξ :=
    (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range l) ↦ show (if N≤j ∧ j≠P+i then ξ else 0) ≤ ξ by split <;> first | exact le_rfl | exact hx)).trans_eq
      (by simp [nsmul_eq_mul])
  simp only [elapsed,eq,Finset.sum_add_distrib,prelim,main]
  constructor <;> linarith

variable {m r n : ℕ}

theorem word_at_zero (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) (w : FMatrix m r)
    (ε u h : ℝ) {b P N i l : ℕ} (np : N ≤ P) (bi : b ≤ i) (il : P+i < l) :
    let V := fixedPreparation p A ε b w (u/(N:ℝ)) N
    polynomialRun p A w ε (wordCount b P) (wordStep P N i u h 0) l =
      V + h • polynomialUpdate p A ε i V := by
  let V := fixedPreparation p A ε b w (u/(N:ℝ)) N
  let E := polynomialUpdate p A ε i V
  have eq (j) : polynomialRun p A w ε (wordCount b P) (wordStep P N i u h 0) j =
      if j ≤ N then fixedPreparation p A ε b w (u/(N:ℝ)) j
      else if P+i < j then V+h • E else V := by
    induction j with
    | zero => simp [polynomialRun,fixedPreparation]
    | succ j ih =>
      rw [polynomialRun,ih]
      by_cases a : j < N
      · simp [wordStep,wordCount,a,a.le,a.trans_le np,Nat.succ_le_of_lt a,fixedPreparation]; rfl
      · by_cases e : j = P+i
        · subst j
          have c : b ≤ i := bi
          have nlt : ¬P+i+1 ≤ N := by omega
          have w0 : (if P+i ≤ N then fixedPreparation p A ε b w (u/(N:ℝ)) (P+i) else V)=V := by
            split <;> rename_i he
            · have eq : P+i=N := by omega
              rw [eq]
            · rfl
          simp [wordStep,wordCount,a,nlt,max_eq_right c,w0,E]
        · have h' : ¬ j+1 ≤ N := by omega
          have iff : (P+i < j+1) ↔ (P+i < j) := by omega
          by_cases jn : j = N
          · subst j; simp [wordStep,e,h',V,show ¬P+i<N+1 by omega]
          · simp [wordStep,a,e,h',iff,show ¬ j≤N by omega]
  simpa [show ¬ l≤N by omega,il,V,E] using eq l

theorem continuous_word {X : Type*} [TopologicalSpace X] (Q : ℝ[X])
    {A : X → Fin (n+1) → FMatrix m r} {w : X → FMatrix m r} {η : ℕ → X → ℝ}
    (ha : ∀ i, Continuous (fun x ↦ A x i)) (hw : Continuous w) (hs : ∀ i, Continuous (η i))
    {ε : ℝ} (hε : 0 < ε) (K : ℕ → ℕ) (t : ℕ) :
    Continuous (fun x ↦ polynomialRun (fun s ↦ s*Q.eval (s^2)) (A x) (w x) ε K (fun i ↦ η i x) t) := by
  induction t with
  | zero => exact hw
  | succ t ih => exact ih.add ((hs t).smul (continuous_polynomial_update Q ha ih hε _))

end MuonMargin
