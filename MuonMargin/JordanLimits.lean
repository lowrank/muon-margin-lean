module

public import MuonMargin.JordanBasin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three and only three limits of the moving four-step mean on (0,1). -/

public section
namespace MuonMargin
open Set Filter
open scoped Topology

private theorem all_four_phases {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i : ℕ, Tendsto (fun k : ℕ ↦ f (4*k+i)) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have tail (i : ℕ) := Metric.tendsto_atTop.mp (h i) ε hε
  obtain ⟨a₀,h₀⟩ := tail 0
  obtain ⟨a₁,h₁⟩ := tail 1
  obtain ⟨a₂,h₂⟩ := tail 2
  obtain ⟨a₃,h₃⟩ := tail 3
  refine ⟨4*(a₀+a₁+a₂+a₃),fun n hn ↦ ?_⟩
  have transport {i : ℕ} (hr : n%4 = i) (hh : dist (f (4*(n/4)+i)) a < ε) :
      dist (f n) a < ε := by rwa [show 4*(n/4)+i = n by omega] at hh
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with hr | hr | hr | hr
  · exact transport hr (h₀ _ (by omega))
  · exact transport hr (h₁ _ (by omega))
  · exact transport hr (h₂ _ (by omega))
  · exact transport hr (h₃ _ (by omega))

private theorem shift_mean {s a : ℝ} (n : ℕ)
    (h : Tendsto (fun j : ℕ ↦ fourMean quintic (quintic^[j] (quintic^[n] s))) atTop (𝓝 a)) :
    Tendsto (fun j : ℕ ↦ fourMean quintic (quintic^[j] s)) atTop (𝓝 a) := by
  apply (tendsto_add_atTop_iff_nat n).mp
  simpa only [Function.iterate_add_apply] using h

private theorem periodic_mean {p : ℝ → ℝ} {x : ℝ} (cycle : p^[4] x = x) :
    ∀ n : ℕ, fourMean p (p^[n] x) = fourMean p x := by
  have rotate {v : ℝ} (hv : p^[4] v = v) : fourMean p (p v) = fourMean p v := by
    change p (p (p (p v))) = v at hv
    change (p v+p (p v)+p (p (p v))+p (p (p (p v))))/4 =
      (v+p v+p (p v)+p (p (p v)))/4
    rw [hv]; ring
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',rotate,ih]
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,cycle]

private theorem periodic_limit {x a : ℝ} (h : quintic^[4] x = x) (v : fourMean quintic x = a) :
    Tendsto (fun j : ℕ ↦ fourMean quintic (quintic^[j] x)) atTop (𝓝 a) := by
  simp only [periodic_mean h,v]
  exact tendsto_const_nhds

private theorem countable_fibers (y : ℝ) : (quintic ⁻¹' {y}).Countable := by
  open Polynomial in
  let P : Polynomial ℝ := C slope*X - C (191/40)*X^3 + C (4063/2000)*X^5 - C y
  have ev (x : ℝ) : P.eval x = quintic x-y := by simp [P,quintic]
  have ne : P ≠ 0 := by
    intro hz
    obtain ⟨h,k⟩ := And.intro (ev 0) (ev 1)
    rw [hz] at h k
    norm_num [quintic,slope] at h k
    linarith
  apply (Polynomial.finite_setOfPred_isRoot ne).countable.mono
  intro s hs
  change P.eval s = 0
  rw [ev,sub_eq_zero]; exact hs

private theorem countable_orbits (z w : ℝ) :
    {s : ℝ | ∃ n : ℕ, quintic^[n] s = z ∨ quintic^[n] s = w ∨ quintic^[n] s = quintic w}.Countable := by
  let E : Set ℝ := {z,w,quintic w}
  have he : E.Countable := by simp [E]
  have pull {S : Set ℝ} (hS : S.Countable) : (quintic ⁻¹' S).Countable := by
    rw [← biUnion_preimage_singleton]
    exact hS.biUnion fun t _ ↦ countable_fibers t
  have hn (n : ℕ) : (quintic^[n] ⁻¹' E).Countable := by
    induction n with
    | zero => exact he
    | succ n ih => exact pull ih
  apply (countable_iUnion hn).mono
  rintro s ⟨n,h⟩
  exact mem_iUnion.mpr ⟨n,by simpa only [mem_preimage,E,mem_insert_iff,mem_singleton_iff] using h⟩

/-- For Jordan's coefficients the four-step mean has precisely three limits.
The two exceptional values occur exactly on the preimages of the shorter
periodic orbits, and those preimages form a countable set. -/
theorem jordan_three_limiting_means :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), quintic^[4] ξ = ξ ∧
    ∃ z ∈ Set.Icc (8680257976/10^10:ℝ) (8680257977/10^10), quintic z = z ∧
    ∃ w ∈ Set.Icc (7092644739/10^10:ℝ) (7092644741/10^10), quintic (quintic w) = w ∧
      let μ := fourMean quintic ξ
      let ν := (w+quintic w)/2
      let limit (s a : ℝ) := Tendsto (fun n : ℕ ↦ fourMean quintic (quintic^[n] s)) atTop (𝓝 a)
      μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8) ∧
      ν ∈ Set.Icc (90662070/10^8:ℝ) (90662073/10^8) ∧
      limit ξ μ ∧ limit z z ∧ limit w ν ∧
      (∀ s ∈ Set.Ioo (0:ℝ) 1,
        (limit s μ ↔ ∀ n : ℕ, quintic^[n] s ≠ z ∧ quintic^[n] s ≠ w ∧ quintic^[n] s ≠ quintic w) ∧
        (limit s z ↔ ∃ n : ℕ, quintic^[n] s = z) ∧
        (limit s ν ↔ ∃ n : ℕ, quintic^[n] s = w ∨ quintic^[n] s = quintic w)) ∧
      {s ∈ Set.Ioo (0:ℝ) 1 | ¬ limit s μ}.Countable := by
  classical
  obtain ⟨ξ,hξ,per,_,_,_,basin⟩ := jordan_four_cycle
  obtain ⟨z,hz,fix,w,hw,two,hv⟩ := jordan_short_cycles
  let μ := fourMean quintic ξ
  let ν := (w+quintic w)/2
  let limit (s a : ℝ) := Tendsto (fun n : ℕ ↦ fourMean quintic (quintic^[n] s)) atTop (𝓝 a)
  have hm := jordan_typical_mean_bounds basin
  have hn : ν ∈ Icc (90662070/10^8:ℝ) (90662073/10^8) := by
    dsimp [ν]; constructor <;> linarith only [hw.1,hw.2,hv.1,hv.2]
  have zm : z < μ := by dsimp [μ]; linarith only [hz.2,hm.1]
  have mn : μ < ν := by dsimp [μ]; linarith only [hm.2,hn.1]
  have lz : limit z z := by
    apply periodic_limit (Function.IsFixedPt.iterate fix 4)
    change (z+quintic z+quintic (quintic z)+quintic (quintic (quintic z)))/4 = z
    simp only [fix]; ring
  have lw : limit w ν := by
    apply periodic_limit
    · change quintic (quintic (quintic (quintic w))) = w; rw [two,two]
    · change (w+quintic w+quintic (quintic w)+quintic (quintic (quintic w)))/4 = _
      simp only [two]; dsimp [ν]; ring
  have lv : limit (quintic w) ν := by
    apply periodic_limit
    · change quintic (quintic (quintic (quintic (quintic w)))) = quintic w; rw [two,two]
    · change (quintic w+quintic (quintic w)+quintic (quintic (quintic w))+
        quintic (quintic (quintic (quintic w))))/4 = _
      simp only [two]; dsimp [ν]; ring
  have localMean (s : ℝ) (h : s ∈ Icc (75281621/100000000:ℝ) (75301621/100000000)) :
      limit s μ := all_four_phases (basin s h)
  have fixedHit {s : ℝ} (h : ∃ n : ℕ, quintic^[n] s = z) : limit s z := by
    obtain ⟨n,hn⟩ := h; apply shift_mean n; rwa [hn]
  have twoHit {s : ℝ} (h : ∃ n : ℕ, quintic^[n] s = w ∨ quintic^[n] s = quintic w) :
      limit s ν := by
    obtain ⟨n,hn | hn⟩ := h
    · apply shift_mean n; rwa [hn]
    · apply shift_mean n; rwa [hn]
  have classify (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      (limit s μ ↔ ∀ n : ℕ, quintic^[n] s ≠ z ∧ quintic^[n] s ≠ w ∧ quintic^[n] s ≠ quintic w) ∧
      (limit s z ↔ ∃ n : ℕ, quintic^[n] s = z) ∧
      (limit s ν ↔ ∃ n : ℕ, quintic^[n] s = w ∨ quintic^[n] s = quintic w) := by
    have cases : limit s μ ∨ (∃ n : ℕ, quintic^[n] s = z) ∨
        ∃ n : ℕ, quintic^[n] s = w ∨ quintic^[n] s = quintic w := by
      obtain ⟨n,inside | fixed | lower | upper⟩ := jordan_basin_alternatives hz fix hw two hv hs
      · exact Or.inl (shift_mean n (localMean _ (by norm_num at inside ⊢; exact inside)))
      · exact Or.inr (Or.inl ⟨n,fixed⟩)
      · exact Or.inr (Or.inr ⟨n,Or.inl lower⟩)
      · exact Or.inr (Or.inr ⟨n,Or.inr upper⟩)
    have excludeFixed (a : limit s μ) (b : limit s z) : False := zm.ne (tendsto_nhds_unique b a)
    have excludeTwo (a : limit s μ) (b : limit s ν) : False := mn.ne (tendsto_nhds_unique a b)
    have disjoint (a : limit s z) (b : limit s ν) : False := (zm.trans mn).ne (tendsto_nhds_unique a b)
    constructor
    · constructor
      · intro l n
        exact ⟨fun h ↦ excludeFixed l (fixedHit ⟨n,h⟩),fun h ↦ excludeTwo l (twoHit ⟨n,Or.inl h⟩),
          fun h ↦ excludeTwo l (twoHit ⟨n,Or.inr h⟩)⟩
      · intro avoid
        rcases cases with normal | ⟨n,h⟩ | ⟨n,h | h⟩
        · exact normal
        · exact ((avoid n).1 h).elim
        · exact ((avoid n).2.1 h).elim
        · exact ((avoid n).2.2 h).elim
    · refine ⟨⟨?_,fixedHit⟩,⟨?_,twoHit⟩⟩
      · intro l
        rcases cases with normal | fixed | two
        · exact (excludeFixed normal l).elim
        · exact fixed
        · exact (disjoint l (twoHit two)).elim
      · intro l
        rcases cases with normal | fixed | two
        · exact (excludeTwo normal l).elim
        · exact (disjoint (fixedHit fixed) l).elim
        · exact two
  refine ⟨ξ,hξ,per,z,hz,fix,w,hw,two,hm,hn,localMean ξ hξ,lz,lw,classify,?_⟩
  apply (countable_orbits z w).mono
  rintro s ⟨hs,h⟩
  by_contra! avoid
  apply h
  apply (classify s hs).1.mpr
  intro n
  exact ⟨fun e ↦ avoid ⟨n,Or.inl e⟩,fun e ↦ avoid ⟨n,Or.inr (Or.inl e)⟩,
    fun e ↦ avoid ⟨n,Or.inr (Or.inr e)⟩⟩

end MuonMargin
