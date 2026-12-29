module

public import MuonMargin.JordanPartition
public import MuonMargin.JordanCycles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Classification of every positive normalized input for Jordan's quintic.
An orbit missing the contracting interval has a least eventual cell rank. On
that tail its branch sequence follows a repelling periodic orbit. Expansion and
boundedness force the two orbits to coincide. -/

public section
namespace MuonMargin
open Set Filter JordanPartition
open scoped Topology

private theorem core_eq : core = Icc (1/2:ℝ) (5/4) := by norm_num [core,interval,unit]
private theorem trap_eq : trap = Icc (75281621/10^8:ℝ) (75301621/10^8) := by
  norm_num [trap,interval,unit]

private theorem stays : MapsTo quintic core core := by
  rw [core_eq]; exact fun _ hx ↦ core_bounds hx.1 hx.2

private theorem enters_core {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ∃ n, quintic^[n] s ∈ core := by
  have inv : MapsTo quintic (Icc (0:ℝ) (5/4)) (Icc (0:ℝ) (5/4)) :=
    fun _ hx ↦ quintic_range hx.1 hx.2
  have bnd (n : ℕ) := inv.iterate n (show s ∈ Icc (0:ℝ) (5/4) from ⟨hs.1.le,by linarith [hs.2]⟩)
  by_contra! never
  have small (n : ℕ) : quintic^[n] s < 1/2 := by
    by_contra! h
    exact never n (core_eq ▸ ⟨h,(bnd n).2⟩)
  have grows (n : ℕ) : (2:ℝ)^n*s ≤ quintic^[n] s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans
        (small_grows (bnd n).1 (small n).le)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop
    ((1/2)/s)).exists
  exact (not_lt_of_ge ((grows n).trans (small n).le)) ((div_lt_iff₀ hs.1).mp hn)

private theorem has_cell (x : ℝ) (hx : x ∈ core) : ∃ c ∈ cells, x ∈ interval c.lo c.hi :=
  covers_sound checked_cover hx

private noncomputable def cell (x : ℝ) : Cell := by
  classical exact if h : x ∈ core then (has_cell x h).choose else default

private theorem chosen {x : ℝ} (hx : x ∈ core) :
    cell x ∈ cells ∧ x ∈ interval (cell x).lo (cell x).hi := by
  classical simpa only [cell,dite_eq_left hx] using (has_cell x hx).choose_spec

private theorem step {x : ℝ} (hx : x ∈ core) (out : x ∉ trap) :
    (cell (quintic x)).rank < (cell x).rank ∨
    ((cell (quintic x)).rank = (cell x).rank ∧ 1 ≤ (cell x).branch ∧
      (cell (quintic x)).branch = successor (cell x).branch) := by
  obtain ⟨a,ha⟩ := chosen hx
  obtain ⟨b,hb⟩ := chosen (stays hx)
  have edge := List.all_eq_true.mp (List.all_eq_true.mp checked_transitions _ a) _ b
  have img := image_sound (List.all_eq_true.mp checked_images _ a) ha
  simp only [transitionCheck,inTrap,Bool.or_eq_true,decide_eq_true_eq] at edge
  rcases edge with h | h | h | h | h
  · exact (out ⟨(unit_mono h.1).trans ha.1,ha.2.trans (unit_mono h.2)⟩).elim
  · exact ((not_lt_of_ge (hb.1.trans img.2)) (unit_lt h)).elim
  · exact ((not_lt_of_ge (img.1.trans hb.2)) (unit_lt h)).elim
  · exact Or.inl h
  · exact Or.inr h

private noncomputable def anchor (z w : ℝ) : ℕ → ℝ
  | 2 => w
  | 3 => quintic w
  | _ => z

private theorem branch_info {x : ℝ} (hx : x ∈ core) :
    (cell x).branch ≤ 3 ∧ x ∈ interval (branchLo (cell x).branch) (branchHi (cell x).branch) := by
  obtain ⟨a,ha⟩ := chosen hx
  obtain ⟨bound,lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp checked_branches _ a)
  exact ⟨bound,(unit_mono lo).trans ha.1,ha.2.trans (unit_mono hi)⟩

private theorem follows_anchor {z w : ℝ} (hz : z ∈ Icc (8680257976/10^10:ℝ) (8680257977/10^10))
    (fix : quintic z = z) (hw : w ∈ Icc (7092644739/10^10:ℝ) (7092644741/10^10))
    (two : quintic (quintic w) = w) (hv : quintic w ∈ Icc (110397694/10^8:ℝ) (110397696/10^8))
    {x : ℝ} (hx : x ∈ core) (active : 1 ≤ (cell x).branch)
    (next : (cell (quintic x)).branch = successor (cell x).branch) :
    anchor z w (cell (quintic x)).branch = quintic (anchor z w (cell x).branch) ∧
    1001/1000*dist x (anchor z w (cell x).branch) ≤ dist (quintic x) (quintic (anchor z w (cell x).branch)) := by
  obtain ⟨bound,hxI⟩ := branch_info hx
  have cases : (cell x).branch = 1 ∨ (cell x).branch = 2 ∨ (cell x).branch = 3 := by omega
  rw [next]
  rcases cases with h | h | h
  · rw [h] at hxI ⊢
    norm_num [branchLo,branchHi,interval,unit] at hxI
    refine ⟨fix.symm,jordan_branch_expansion (Or.inl ⟨rfl,rfl⟩) ?_ ?_⟩
    · constructor <;> linarith only [hxI.1,hxI.2]
    · change z ∈ _; constructor <;> linarith only [hz.1,hz.2]
  · rw [h] at hxI ⊢
    norm_num [branchLo,branchHi,interval,unit] at hxI
    refine ⟨rfl,jordan_branch_expansion (Or.inr (Or.inl ⟨rfl,rfl⟩)) ?_ ?_⟩
    · constructor <;> linarith only [hxI.1,hxI.2]
    · change w ∈ _; constructor <;> linarith only [hw.1,hw.2]
  · rw [h] at hxI ⊢
    norm_num [branchLo,branchHi,interval,unit] at hxI
    refine ⟨two.symm,jordan_branch_expansion (Or.inr (Or.inr ⟨rfl,rfl⟩)) ?_ ?_⟩
    · constructor <;> linarith only [hxI.1,hxI.2]
    · change quintic w ∈ _; constructor <;> linarith only [hv.1,hv.2]

/-- Every normalized positive input eventually enters the attracting interval
or lands exactly on one of the two repelling orbits. -/
theorem jordan_basin_alternatives {z w : ℝ}
    (hz : z ∈ Icc (8680257976/10^10:ℝ) (8680257977/10^10)) (fix : quintic z = z)
    (hw : w ∈ Icc (7092644739/10^10:ℝ) (7092644741/10^10)) (two : quintic (quintic w) = w)
    (hv : quintic w ∈ Icc (110397694/10^8:ℝ) (110397696/10^8))
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ∃ n : ℕ,
    quintic^[n] s ∈ Icc (75281621/10^8:ℝ) (75301621/10^8) ∨
      quintic^[n] s = z ∨ quintic^[n] s = w ∨ quintic^[n] s = quintic w := by
  classical
  obtain ⟨k,hk⟩ := enters_core hs
  let v (j : ℕ) := quintic^[j] (quintic^[k] s)
  have inside (j : ℕ) : v j ∈ core := stays.iterate j hk
  have succ (j : ℕ) : v (j+1) = quintic (v j) := Function.iterate_succ_apply' ..
  have shift (j : ℕ) : quintic^[j+k] s = v j := Function.iterate_add_apply ..
  by_cases hit : ∃ j, v j ∈ trap
  · obtain ⟨j,hj⟩ := hit
    exact ⟨j+k,Or.inl (shift j ▸ trap_eq ▸ hj)⟩
  push Not at hit
  let r (j : ℕ) := (cell (v j)).rank
  have mon : Antitone r := antitone_nat_of_succ_le fun j ↦ by
    rcases step (inside j) (hit j) with h | h <;> change (cell (v (j+1))).rank ≤ _ <;> rw [succ]
    · exact h.le
    · exact h.1.le
  have attained : ∃ m, ∃ j, r j = m := ⟨_,0,rfl⟩
  obtain ⟨j,minimal⟩ := Nat.find_spec attained
  have stable (n : ℕ) : r (j+n) = r j := le_antisymm (mon (Nat.le_add_right ..))
    (minimal ▸ Nat.find_min' attained ⟨j+n,rfl⟩)
  let a (i : ℕ) := anchor z w (cell (v i)).branch
  have advance (n : ℕ) : 1001/1000*dist (v (j+n)) (a (j+n)) ≤
      dist (v (j+(n+1))) (a (j+(n+1))) := by
    let i := j+n
    have eqRank : (cell (quintic (v i))).rank = (cell (v i)).rank := by
      rw [← succ]; exact (stable (n+1)).trans (stable n).symm
    rcases step (inside i) (hit i) with h | h
    · exact ((ne_of_lt h) eqRank).elim
    obtain ⟨move,grow⟩ := follows_anchor hz fix hw two hv (inside i) h.2.1 h.2.2
    change _ ≤ dist (v (i+1)) (anchor z w (cell (v (i+1))).branch)
    rw [succ,move]; exact grow
  have bounded (i : ℕ) : dist (v i) (a i) ≤ 2 := by
    have h := inside i; rw [core_eq] at h
    have ha : a i ∈ Icc (1/2:ℝ) (5/4) := by
      unfold a anchor
      split <;> constructor <;> linarith only [hz.1,hz.2,hw.1,hw.2,hv.1,hv.2]
    rw [Real.dist_eq,abs_le]; constructor <;> linarith only [h.1,h.2,ha.1,ha.2]
  have lower (n : ℕ) : (1001/1000:ℝ)^n*dist (v j) (a j) ≤ dist (v (j+n)) (a (j+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (advance n)
  have same : v j = a j := by
    by_contra ne
    have pos := dist_pos.mpr ne
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 1001/1000)).eventually_gt_atTop
      (2/dist (v j) (a j))).exists
    exact (not_lt_of_ge ((lower n).trans (bounded _))) ((div_lt_iff₀ pos).mp hn)
  refine ⟨j+k,Or.inr ?_⟩
  rw [shift,same]
  unfold a anchor
  split <;> simp

end MuonMargin
