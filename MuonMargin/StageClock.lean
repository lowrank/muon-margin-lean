module

public import MuonMargin.RecoverySchedules
import Mathlib.Tactic.Linarith

/-! # Concatenation of finite training stages -/

@[expose] public section
open Filter
open scoped Topology
namespace MuonMargin

def stageStart (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => stageStart l b + l b

theorem start_strict {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) : StrictMono (stageStart l) :=
  strictMono_nat_of_lt_succ (fun b ↦ Nat.lt_add_of_pos_right (hl b))

theorem start_ge {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) (b : ℕ) : b ≤ stageStart l b :=
  (start_strict hl).id_le b

noncomputable def stageOf (l : ℕ → ℕ) (hl : ∀ b, 0 < l b) (t : ℕ) :=
  Nat.find (show ∃ b, t < stageStart l (b+1) from ⟨t,(Nat.lt_succ_self _).trans_le (start_ge hl _)⟩)

theorem stageOf_spec {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) (t : ℕ) :
    stageStart l (stageOf l hl t) ≤ t ∧ t < stageStart l (stageOf l hl t + 1) := by
  let b := stageOf l hl t
  have top : t < stageStart l (b+1) := Nat.find_spec (p:=fun j ↦ t < stageStart l (j+1)) _
  refine ⟨?_,top⟩
  by_contra! h
  change t < stageStart l b at h
  have bn : b ≠ 0 := by intro hb; rw [hb] at h; exact Nat.not_lt_zero _ h
  have lit : b-1 < stageOf l hl t := by change b-1 < b; omega
  have miss := Nat.find_min (p:=fun j ↦ t < stageStart l (j+1)) _ lit
  have eq : b-1+1 = b := by omega
  exact miss (by simpa only [eq] using h)

theorem stageOf_slot {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) (b i : ℕ) (hi : i < l b) :
    stageOf l hl (stageStart l b+i) = b := by
  obtain ⟨a,c⟩ := stageOf_spec hl (stageStart l b+i)
  have ub : stageStart l b + i < stageStart l (b+1) := Nat.add_lt_add_left hi _
  have lb : stageStart l b ≤ stageStart l b+i := Nat.le_add_right ..
  have st := (start_strict hl).monotone
  rcases lt_trichotomy (stageOf l hl (stageStart l b+i)) b with less|eq|more
  · exact ((c.trans_le (st less)).not_ge lb).elim
  · exact eq
  · exact ((ub.trans_le (st more)).not_ge a).elim

theorem stageOf_tendsto {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) : Tendsto (stageOf l hl) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (stageStart l b)] with t ht
  by_contra! h
  exact (stageOf_spec hl t).2.not_ge (((start_strict hl).monotone h).trans ht)

noncomputable def spliceStages {T : Type*} {l : ℕ → ℕ} (hl : ∀ b, 0 < l b)
    (f : ℕ → ℕ → T) (t : ℕ) := f (stageOf l hl t) (t-stageStart l (stageOf l hl t))

theorem splice_slot {T : Type*} {l : ℕ → ℕ} (hl : ∀ b, 0 < l b)
    (f : ℕ → ℕ → T) (b i : ℕ) (hi : i < l b) :
    spliceStages hl f (stageStart l b+i) = f b i := by simp [spliceStages,stageOf_slot hl b i hi]

theorem slot_decompose {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) (t : ℕ) :
    ∃ b i, t = stageStart l b+i ∧ i < l b := by
  obtain ⟨lo,up⟩ := stageOf_spec hl t
  rw [stageStart] at up
  exact ⟨stageOf l hl t,t-stageStart l (stageOf l hl t),by omega,by omega⟩

theorem elapsed_stage {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) (η : ℕ → ℕ → ℝ)
    (b i : ℕ) (hi : i ≤ l b) :
    elapsed (spliceStages hl η) (stageStart l b+i) =
      elapsed (spliceStages hl η) (stageStart l b) + elapsed (η b) i := by
  induction i with
  | zero => simp [elapsed]
  | succ i ih =>
    rw [← Nat.add_assoc,elapsed,Finset.sum_range_succ,splice_slot hl η b i (by omega)]
    change elapsed (spliceStages hl η) (stageStart l b+i) + η b i = _
    rw [ih (by omega)]
    simp [elapsed,Finset.sum_range_succ,add_assoc]

theorem run_stage {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) (ε : ℝ) {l : ℕ → ℕ} (hl : ∀ b, 0 < l b) (K : ℕ → ℕ → ℕ)
    (η : ℕ → ℕ → ℝ) (b i : ℕ) (hi : i ≤ l b) :
    polynomialRun p A w ε (spliceStages hl K) (spliceStages hl η) (stageStart l b+i) =
    polynomialRun p A (polynomialRun p A w ε (spliceStages hl K) (spliceStages hl η) (stageStart l b))
      ε (K b) (η b) i := by
  induction i with
  | zero => simp [polynomialRun]
  | succ i ih =>
    rw [← Nat.add_assoc,polynomialRun,ih (by omega),splice_slot hl η b i (by omega),
      splice_slot hl K b i (by omega)]
    rfl

end MuonMargin
