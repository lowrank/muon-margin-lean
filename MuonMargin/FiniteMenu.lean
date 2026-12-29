module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A finite randomized choice uniform over a compact family -/

public section
open Set MeasureTheory
namespace MuonMargin

/-- A linear functional separating a compact set of error vectors from a
positive orthant gives nonnegative weights with sum one. -/
private theorem weights_of_separation {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (hn : C.Nonempty) (hc : IsCompact C) (hv : Convex ℝ C) (δ : ℝ)
    (h : ∀ y ∈ C, ∃ i, y i < δ) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ y ∈ C, ∑ i, w i*y i < δ := by
  classical
  let d : ι → ℝ := fun _ ↦ δ
  have disj : Disjoint C (Ici d) := disjoint_left.mpr (fun ⦃y⦄ hy hd ↦ by
    obtain ⟨i,hi⟩ := h _ hy
    exact (hi.not_ge (hd i)))
  obtain ⟨f,u,v,below,uv,above⟩ := geometric_hahn_banach_compact_closed hv hc (convex_Ici d) isClosed_Ici disj
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let a (i : ι) := f (e i)
  have coord (y : ι → ℝ) : f y = ∑ i, a i*y i := by
    have repr : y = ∑ i, y i • e i := by
      ext j
      simp [e,Pi.single_apply,Finset.sum_apply]
    calc f y = f (∑ i, y i • e i) := congrArg f repr
         _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..)
  have pos (i : ι) : 0 ≤ a i := by
    by_contra! neg
    let t := (|f d-v|+1)/(-a i)
    have tp : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr neg.le)
    have mem : d+t • e i ∈ Ici d := by
      intro j
      have en : 0 ≤ e i j := by simp [e,Pi.single_apply]; split <;> norm_num
      exact le_add_of_nonneg_right (mul_nonneg tp en)
    have l := above _ mem
    rw [map_add,map_smul,smul_eq_mul] at l
    have eq : t*(-a i) = |f d-v|+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr neg.ne)
    change v < f d+t*a i at l
    linarith [le_abs_self (f d-v)]
  let s := ∑ i, a i
  have sp : 0 < s := by
    obtain ⟨y,hy⟩ := hn
    by_contra! hz
    have eq : ∑ i, a i = 0 := le_antisymm hz (Finset.sum_nonneg (fun i _ ↦ pos i))
    have zeros := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ pos i)).mp eq
    have y0 : f y = 0 := by rw [coord]; simp [fun i ↦ zeros i (Finset.mem_univ i)]
    have d0 : f d = 0 := by rw [coord]; simp [fun i ↦ zeros i (Finset.mem_univ i)]
    linarith [below _ hy,above d (le_refl d)]
  refine ⟨fun i ↦ a i/s,fun i ↦ div_nonneg (pos i) sp.le,?_,?_⟩
  · rw [← Finset.sum_div]; exact div_self sp.ne'
  · intro y hy
    have ll := (below _ hy).trans (uv.trans (above d (le_refl d)))
    rw [coord y,coord d] at ll
    simp only [d,← Finset.sum_mul] at ll
    simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
    exact (div_lt_iff₀ sp).mpr (by simpa [s,mul_comm] using ll)

theorem compact_finite_menu {X A : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (e : A → C(X,ℝ)) (δ : ℝ)
    (prior : ∀ μ : ProbabilityMeasure X, ∃ a, (∫ x, e a x ∂(μ : Measure X)) < δ) :
    ∃ F : Finset A, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ x, ∑ i, w i * e i.val x < δ := by
  classical
  let U (a : A) := {μ : ProbabilityMeasure X | (∫ x, e a x ∂(μ : Measure X)) < δ}
  have opened (a : A) : IsOpen (U a) := isOpen_lt (ProbabilityMeasure.continuous_integral_continuousMap (e a)) continuous_const
  obtain ⟨F,cover⟩ := isCompact_univ.elim_finite_subcover U opened
    (fun μ _ ↦ by obtain ⟨a,ha⟩ := prior μ; exact mem_iUnion.mpr ⟨a,ha⟩)
  let V (μ : ProbabilityMeasure X) (i : F) := ∫ x, e i.val x ∂(μ : Measure X)
  have vc : Continuous V := continuous_pi (fun i ↦ ProbabilityMeasure.continuous_integral_continuousMap (e i.val))
  have vconv : Convex ℝ (range V) := by
    rintro x ⟨μ,rfl⟩ y ⟨ν,rfl⟩ a b ha hb hab
    let M := ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)
    have hM : IsProbabilityMeasure M := ⟨by simp [M,← ENNReal.ofReal_add ha hb,hab]⟩
    refine ⟨⟨M,hM⟩,?_⟩
    ext i
    have it (π : ProbabilityMeasure X) : Integrable (e i.val) (π : Measure X) :=
      (e i.val).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x, e i.val x ∂M) = a * V μ i + b * V ν i
    rw [show M = _ from rfl, integral_add_measure ((it μ).smul_measure ENNReal.ofReal_ne_top)
      ((it ν).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rfl
  let point (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩
  have nonempty : (range V).Nonempty := ⟨_,mem_range_self (point (Classical.arbitrary X))⟩
  obtain ⟨w,wp,ws,wb⟩ := weights_of_separation nonempty (isCompact_range vc) vconv δ
    (by rintro y ⟨μ,rfl⟩; obtain ⟨a,ha,hu⟩ := mem_iUnion₂.mp (cover (mem_univ μ)); exact ⟨⟨a,ha⟩,hu⟩)
  refine ⟨F,w,wp,ws,fun x ↦ ?_⟩
  simpa [V,point] using wb _ (mem_range_self (point x))

end MuonMargin
