module

public import MuonMargin.FiniteMenu
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! # Choosing the duration and counts for a probability distribution of samples -/

public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

/-- If for each sample all sufficiently long preliminary runs are regular at
almost every duration, a single finite preliminary length, count index, and duration
have small expected error for any specified prior. No uniform convergence in
the sample or in the duration is assumed. -/
theorem trial_small_integral {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    (ν : Measure X) (τ : Measure T) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    (e : ℕ → ℕ → X × T → ℝ) (me : ∀ n k, Measurable (e n k)) {B : ℝ}
    (bd : ∀ n k z, 0 ≤ e n k z ∧ e n k z ≤ B)
    (regular : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, ∀ᵐ t ∂τ, Tendsto (fun k ↦ e n k (x,t)) atTop (𝓝 0))
    {S : Set T} (support : ∀ᵐ t ∂τ, t ∈ S) (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n k, J ≤ k ∧ ∃ t ∈ S, (∫ x, e n k (x,t) ∂ν) < δ := by
  classical
  let G (n : ℕ) := {z : X × T | Tendsto (fun k ↦ e n k z) atTop (𝓝 0)}
  have mg (n) : MeasurableSet (G n) := measurableSet_tendsto (𝓝 0) (me n)
  let P := ν.prod τ
  have good : ∀ᵐ z ∂P, ∀ᶠ n in atTop, z ∈ G n := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [regular] with x hx
      obtain ⟨N,hN⟩ := eventually_atTop.mp hx
      have all : ∀ᵐ t ∂τ, ∀ n, N ≤ n → (x,t) ∈ G n := ae_all_iff.mpr (fun n ↦ by
        by_cases h : N ≤ n
        · exact (hN n h).mono (fun t ht _ ↦ ht)
        · exact Eventually.of_forall (fun _ hh ↦ (h hh).elim))
      exact all.mono (fun _ h ↦ eventually_atTop.mpr ⟨N,h⟩)
    · simp only [eventually_atTop, ofPred_exists, ofPred_forall]
      exact MeasurableSet.iUnion (fun N ↦ MeasurableSet.iInter (fun n ↦
        MeasurableSet.iInter (fun _ : N ≤ n ↦ mg n)))
  let B' := max B 0
  have hb : 0 ≤ B' := le_max_right _ _
  let bad (n : ℕ) := (G n)ᶜ.indicator (fun _ : X × T ↦ B')
  have badM (n) : Measurable (bad n) := measurable_const.indicator (mg n).compl
  have badBd (n z) : ‖bad n z‖ ≤ B' := by by_cases hz : z ∈ G n <;> simp [bad,hz,abs_of_nonneg hb,hb]
  have badLim : Tendsto (fun n ↦ ∫ z, bad n z ∂P) atTop (𝓝 0) := by
    have conv : ∀ᵐ z ∂P, Tendsto (fun n ↦ bad n z) atTop (𝓝 (0:ℝ)) := by
      filter_upwards [good] with z hz
      apply tendsto_const_nhds.congr'
      exact hz.mono (fun n hn ↦ by simp [bad,hn])
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ B')
      (fun n ↦ (badM n).aestronglyMeasurable) (integrable_const B')
      (fun n ↦ Eventually.of_forall (badBd n)) conv
  obtain ⟨n,hn⟩ := (badLim.eventually_lt_const (half_pos hδ)).exists
  let part (k : ℕ) := (G n).indicator (e n k)
  have partM (k) : Measurable (part k) := (me n k).indicator (mg n)
  have partBd (k z) : ‖part k z‖ ≤ B' := by
    by_cases hz : z ∈ G n
    · simpa [part,hz,abs_of_nonneg (bd n k z).1] using (show e n k z ≤ B' from (bd n k z).2.trans (le_max_left B 0))
    · simp [part,hz,hb]
  have partLim : Tendsto (fun k ↦ ∫ z, part k z ∂P) atTop (𝓝 0) := by
    have conv (z) : Tendsto (fun k ↦ part k z) atTop (𝓝 (0:ℝ)) := by
      by_cases hz : z ∈ G n
      · simpa [part,hz] using (show Tendsto _ _ _ from hz)
      · simp [part,hz]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ B')
      (fun k ↦ (partM k).aestronglyMeasurable) (integrable_const B')
      (fun k ↦ Eventually.of_forall (partBd k)) (Eventually.of_forall conv)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop J).and (partLim.eventually_lt_const (half_pos hδ))).exists
  have intE : Integrable (e n k) P := (integrable_const B').mono' (me n k).aestronglyMeasurable
    (Eventually.of_forall (fun z ↦ by simpa [abs_of_nonneg (bd n k z).1] using (show e n k z ≤ B' from (bd n k z).2.trans (le_max_left B 0))))
  have iBad := (integrable_const (μ:=P) B').mono' (badM n).aestronglyMeasurable
    (Eventually.of_forall (badBd n))
  have iPart := (integrable_const (μ:=P) B').mono' (partM k).aestronglyMeasurable
    (Eventually.of_forall (partBd k))
  have small : (∫ z, e n k z ∂P) < δ := by
    have le := integral_mono intE (iPart.add iBad) (show ∀ z, e n k z ≤ part k z + bad n z from fun z ↦ by
      by_cases hz : z ∈ G n
      · simp [part,bad,hz]
      · simpa [part,bad,hz] using (show e n k z ≤ B' from (bd n k z).2.trans (le_max_left B 0)))
    simp only [Pi.add_apply,integral_add iPart iBad] at le
    linarith
  refine ⟨n,k,hk,?_⟩
  by_contra! contra
  have lower := integral_mono_ae (integrable_const (μ:=τ) δ) intE.integral_prod_right
    (support.mono (fun t ht ↦ contra t ht))
  rw [integral_prod_symm _ intE] at small
  simp at lower
  linarith

end MuonMargin
