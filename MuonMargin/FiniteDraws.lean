module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.FunProp

/-! # Integration over the next draw of a finite independent experiment -/

@[expose] public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace MuonMargin

variable {D : ℕ → Type*}

/-- A function of the draws strictly before stage b. -/
def Past {T : Type*} (b : ℕ) (f : (∀ j, D j) → T) : Prop :=
  ∀ u v, (∀ j, j < b → u j = v j) → f u = f v

theorem Past.mono {T : Type*} {b c : ℕ} {f : (∀ j, D j) → T} (h : Past b f) (le : b ≤ c) :
    Past c f := fun u v he ↦ h u v (fun j hj ↦ he j (hj.trans_le le))

abbrev PriorDigits (D : ℕ → Type*) (b : ℕ) := (j : ↥(Finset.range b)) → D j

noncomputable def extendDigits [∀ i, Nonempty (D i)] (b : ℕ) (x : PriorDigits D b) : ∀ j, D j :=
  fun j ↦ if hj : j ∈ Finset.range b then x ⟨j,hj⟩ else Classical.choice inferInstance

theorem Past.extend_eq [∀ i, Nonempty (D i)] {T : Type*} {b : ℕ} {f : (∀ j, D j) → T}
    (h : Past b f) (ω : ∀ j, D j) : f (extendDigits b ((Finset.range b).restrict ω)) = f ω :=
  h _ _ (fun j hj ↦ by simp [extendDigits,Finset.mem_range.mpr hj,Finset.restrict])

variable [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

theorem Past.measurable {T : Type*} [MeasurableSpace T] {b : ℕ} {f : (∀ j, D j) → T}
    (h : Past b f) : Measurable f := by
  have m : Measurable (fun x : PriorDigits D b ↦ f (extendDigits b x)) := .of_discrete
  convert m.comp (measurable_restrict (Finset.range b)) using 1
  exact (funext h.extend_eq).symm

theorem Past.integrable {b : ℕ} {f : (∀ j, D j) → ℝ} (h : Past b f)
    (P : Measure (∀ j, D j)) [IsFiniteMeasure P] : Integrable f P := by
  classical
  let bound := ∑ x : PriorDigits D b, |f (extendDigits b x)|
  apply (integrable_const bound).mono' h.measurable.aestronglyMeasurable
  refine Eventually.of_forall (fun ω ↦ ?_)
  rw [Real.norm_eq_abs, ← h.extend_eq ω]
  exact Finset.single_le_sum (f := fun x : PriorDigits D b ↦ |f (extendDigits b x)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

/-- Average over the fresh draw while holding the observed history fixed. -/
theorem integral_next_draw (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (b : ℕ) (F : (∀ j, D j) → D b → ℝ) (past : ∀ c, Past b (fun ω ↦ F ω c)) :
    (∫ ω, F ω (ω b) ∂Measure.infinitePi ν) =
      ∫ ω, (∫ c, F ω c ∂ν b) ∂Measure.infinitePi ν := by
  classical
  let P := Measure.infinitePi ν
  let H : (∀ j, D j) → PriorDigits D b := (Finset.range b).restrict
  let G : PriorDigits D b × D b → ℝ := fun z ↦ F (extendDigits b z.1) z.2
  have hm : Measurable H := measurable_restrict _
  have xm : Measurable (fun ω : ∀ j, D j ↦ ω b) := measurable_pi_apply b
  have gm : Measurable G := .of_discrete
  have val (ω) (c) : G (H ω,c) = F ω c := (past c).extend_eq ω
  have indep : IndepFun H (fun ω ↦ ω b) P := by
    have all := iIndepFun_infinitePi (P := ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
    have hi := all.indepFun_finset (Finset.range b) {b}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) (fun j ↦ measurable_pi_apply j)
    exact hi.comp measurable_id (measurable_pi_apply (⟨b,by simp⟩ : ↥({b} : Finset ℕ)))
  have pair := indep.map_prod_eq_prod_map_map hm.aemeasurable xm.aemeasurable
  rw [Measure.infinitePi_map_eval] at pair
  have gi : Integrable G ((P.map H).prod (ν b)) := by
    apply (integrable_const (∑ z, |G z|)).mono' gm.aestronglyMeasurable
    exact Eventually.of_forall (fun z ↦ Finset.single_le_sum (f:=fun x ↦ |G x|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
  have im : Measurable (fun x : PriorDigits D b ↦ ∫ c, G (x,c) ∂ν b) := .of_discrete
  calc
    _ = ∫ z, G z ∂P.map (fun ω ↦ (H ω,ω b)) := by
      rw [integral_map (hm.prodMk xm).aemeasurable gm.aestronglyMeasurable]; simp only [val,P]
    _ = ∫ x, (∫ c, G (x,c) ∂ν b) ∂P.map H := by rw [pair,integral_prod _ gi]
    _ = _ := by rw [integral_map hm.aemeasurable im.aestronglyMeasurable]; simp only [val,P]

theorem ae_summable_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (fi : ∀ j, Integrable (f j) P) (fp : ∀ j ω, 0 ≤ f j ω)
    (hs : Summable (fun j ↦ ∫ ω, f j ω ∂P)) : ∀ᵐ ω ∂P, Summable (fun j ↦ f j ω) := by
  have expNorm (j) : eLpNorm (f j) 1 P = ENNReal.ofReal (∫ ω, f j ω ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm (fi j).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (fi j) (Eventually.of_forall (fp j))]
    exact lintegral_congr (fun ω ↦ by simp [Real.enorm_eq_ofReal_abs,abs_of_nonneg (fp j ω)])
  apply (summable_norm_of_tsum_eLpNorm_ne_top (p := 1) (f := f) (μ := P) le_rfl ?_).mono
  · intro ω h; simpa only [Real.norm_eq_abs,abs_of_nonneg (fp _ _)] using h
  · simp only [expNorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg (fp j)) hs]
    exact ENNReal.ofReal_ne_top

end MuonMargin
