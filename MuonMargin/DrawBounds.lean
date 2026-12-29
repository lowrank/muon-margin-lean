module

public import MuonMargin.FiniteDraws
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.Linarith

/-! # Bounded accumulated errors for independent finite draws -/

public section
open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace MuonMargin

variable {D : ℕ → Type*} [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

private theorem past_set (b : ℕ) (S : Set (∀ j, D j)) :
    MeasurableSet[MeasurableSpace.comap ((Finset.range b).restrict (π:=D)) inferInstance] S ↔
      Past b (fun ω ↦ ω ∈ S) := by
  constructor
  · rintro ⟨T,_,rfl⟩ u v h
    have eq : (Finset.range b).restrict u = (Finset.range b).restrict v :=
      funext (fun j ↦ h j (Finset.mem_range.mp j.property))
    change ((Finset.range b).restrict u ∈ T) = ((Finset.range b).restrict v ∈ T)
    rw [eq]
  · intro h
    exact ⟨{x | extendDigits b x ∈ S},(Set.to_countable _).measurableSet,
      Set.ext (fun ω ↦ Iff.of_eq (h.extend_eq ω))⟩

private noncomputable def digitFiltration (D : ℕ → Type*) [∀ i, MeasurableSpace (D i)]
    [∀ i, MeasurableSingletonClass (D i)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] :
    Filtration ℕ (inferInstance : MeasurableSpace (∀ i, D i)) where
  seq b := MeasurableSpace.comap ((Finset.range b).restrict (π:=D)) inferInstance
  mono' _ _ le _S h := (past_set _ _).mpr (((past_set _ _).mp h).mono le)
  le' b := (show Measurable ((Finset.range b).restrict (π:=D)) from measurable_restrict _).comap_le

/-- The expected one-step increase of a nonnegative adapted process is
nonnegative and bounded by a summable deterministic sequence. Its values are
therefore bounded almost surely. This will be applied to squared discrepancies. -/
theorem bounded_energy_draws (ν : ∀ i, Measure (D i)) [∀ i, IsProbabilityMeasure (ν i)]
    (V : ℕ → (∀ j, D j) → ℝ) (L : (b : ℕ) → (∀ j, D j) → D b → ℝ)
    (pv : ∀ b, Past b (V b)) (pl : ∀ b c, Past b (fun ω ↦ L b ω c))
    (pos : ∀ b ω, 0 ≤ V b ω) (step : ∀ b ω, V (b+1) ω = L b ω (ω b))
    (a : ℕ → ℝ) (ha : ∀ b, 0 ≤ a b) (sa : Summable a)
    (inc : ∀ b ω, V b ω ≤ (∫ c, L b ω c ∂ν b) ∧ (∫ c, L b ω c ∂ν b) ≤ V b ω + a b) :
    ∀ᵐ ω ∂Measure.infinitePi ν, ∃ B : ℝ, ∀ b, V b ω ≤ B := by
  classical
  let P := Measure.infinitePi ν
  let G := digitFiltration D
  have vi (b) := (pv b).integrable P
  have adap : StronglyAdapted G V := by
    intro b
    apply Measurable.stronglyMeasurable
    intro s _
    exact (past_set (D:=D) b (V b ⁻¹' s)).mpr (fun u v eq ↦ congrArg (fun z ↦ z ∈ s) (pv b u v eq))
  have sub : Submartingale V G P := by
    apply submartingale_of_setIntegral_le_succ adap vi
    intro b s hs
    have sm := G.le b s hs
    have ps := (past_set (D:=D) b s).mp hs
    let F (ω : ∀ j, D j) (c : D b) := if ω ∈ s then L b ω c else 0
    have pf (c) : Past b (fun ω ↦ F ω c) := by
      intro u v h; simp only [F,ps u v h,pl b c u v h]
    have pre : Past b (fun ω ↦ ∫ c, F ω c ∂ν b) := fun u v h ↦ by
      simp only [fun c ↦ pf c u v h]
    rw [← integral_indicator sm,← integral_indicator sm]
    have eq : s.indicator (V (b+1)) = fun ω ↦ F ω (ω b) := by
      funext ω; by_cases mem : ω ∈ s <;> simp [F,mem,step]
    rw [eq,integral_next_draw ν b F pf]
    apply integral_mono ((vi b).indicator sm) (pre.integrable P)
    intro ω
    by_cases mem : ω ∈ s
    · simpa [F,mem] using (inc b ω).1
    · simp [F,mem]
  have ub (b) : (∫ ω, V b ω ∂P) ≤ (∫ ω, V 0 ω ∂P) + ∑ j ∈ Finset.range b, a j := by
    induction b with
    | zero => simp
    | succ b ih =>
      have pre : Past b (fun ω ↦ ∫ c, L b ω c ∂ν b) :=
        fun u v h ↦ by simp only [fun c ↦ pl b c u v h]
      have h := integral_mono (pre.integrable P) ((vi b).add (integrable_const (a b))) (fun ω ↦ (inc b ω).2)
      dsimp [Pi.add_apply] at h
      rw [integral_add (vi b) (integrable_const _),integral_const] at h
      simp at h
      simp_rw [step b]
      rw [integral_next_draw ν b _ (pl b),Finset.sum_range_succ]
      linarith only [ih,h]
  let R := (∫ ω, V 0 ω ∂P) + ∑' i, a i
  have en (b) : eLpNorm (V b) 1 P ≤ ENNReal.ofReal R := by
    rw [eLpNorm_one_eq_lintegral_enorm (vi b).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (vi b)]
    simp only [Real.norm_eq_abs,abs_of_nonneg (pos b _)]
    exact ENNReal.ofReal_le_ofReal ((ub b).trans (add_le_add_right (sa.sum_le_tsum (Finset.range b) (fun i _ ↦ ha i)) _))
  filter_upwards [sub.exists_ae_tendsto_of_bdd (R:=R.toNNReal) en] with ω hω
  obtain ⟨c,hc⟩ := hω
  obtain ⟨B,hB⟩ := hc.bddAbove_range
  exact ⟨B,fun j ↦ hB ⟨j,rfl⟩⟩

end MuonMargin
