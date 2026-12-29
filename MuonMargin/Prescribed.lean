module

public import MuonMargin.Prescription
public import MuonMargin.PrescribedRates
import Mathlib.Tactic.FunProp

/-! # Prescribed-count recovery for almost-everywhere scalar orbit means -/

public section
open Filter Set MeasureTheory Polynomial
open scoped Topology
namespace MuonMargin

private theorem measurable_success {m r n : ℕ} (Q : ℝ[X]) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) {ε : ℝ} (hε : 0 < ε) (μ g : ℝ) (K : ℕ → ℕ) :
    MeasurableSet {η | ScheduleRecovery (fun s ↦ s*Q.eval (s^2)) A w ε μ g K η} := by
  let p (s : ℝ) := s*Q.eval (s^2)
  let W (t : ℕ) (η : ℕ → ℝ) := polynomialRun p A w ε K η t
  have wc t : Continuous (W t) := continuous_word Q (A:=fun _ : ℕ → ℝ ↦ A) (w:=fun _ ↦ w)
    (η:=fun j (f : ℕ → ℝ) ↦ f j) (fun _ ↦ continuous_const) continuous_const (fun i ↦ continuous_apply i) hε K t
  have ec t : Measurable (fun η : ℕ → ℝ ↦ elapsed η t) :=
    Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)
  have cont : Continuous (minScore A) := Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ ↦ by fun_prop)
  have op : Continuous (fun x : FMatrix m r ↦ opNorm x) := (asOperator m r).continuous_of_finiteDimensional.norm
  have score t : Measurable (fun η ↦ spectralScore A (W t η)) := (cont.comp (wc t)).measurable.div (op.comp (wc t)).measurable
  have lm t : Measurable (fun η ↦ Real.log (loss A 1 (W t η))) := by
    apply Real.measurable_log.comp
    exact ((continuous_finsetSum _ (fun i _ ↦ (continuous_const.mul
      ((continuous_const (y:=A i)).inner (wc t))).rexp)).div_const _).measurable
  let pred (c : ℕ) (t : ℕ) (η : ℕ → ℝ) := |-Real.log (loss A 1 (W t η))-μ*g*elapsed η t| ≤ (c+1:ℕ) ∧
      0 ≤ g-spectralScore A (W t η) ∧ g-spectralScore A (W t η) ≤ (c+1:ℕ)/elapsed η t
  have pm c t : MeasurableSet {η | pred c t η} := (measurableSet_le
    (continuous_abs.measurable.comp ((lm t).neg.sub (measurable_const.mul (ec t)))) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_const.sub (score t))).inter
      (measurableSet_le (measurable_const.sub (score t)) (measurable_const.div (ec t))))
  let valid (η : ℕ → ℝ) := (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto (elapsed η) atTop atTop
  have vm : MeasurableSet {η | valid η} := by
    change MeasurableSet ({η : ℕ → ℝ | ∀ t, 0 < η t} ∩
      ({η : ℕ → ℝ | Tendsto η atTop (𝓝 0)} ∩ {η | Tendsto (elapsed η) atTop atTop}))
    rw [ofPred_forall]
    exact (MeasurableSet.iInter (fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j))).inter
      ((measurableSet_tendsto _ (fun i ↦ measurable_pi_apply i)).inter (measurableSet_tendsto _ ec))
  have eq : {η | ScheduleRecovery p A w ε μ g K η} =
      {η | valid η} ∩ {η | ∃ c : ℕ, ∀ᶠ t in atTop, pred c t η} := by
    ext η
    constructor
    · rintro ⟨pos,sm,divg,C,_,rates⟩
      obtain ⟨c,hc⟩ := exists_nat_gt C
      refine ⟨⟨pos,sm,divg⟩,c,?_⟩
      filter_upwards [rates,divg.eventually_ge_atTop 1] with t ht time
      have bigger : C ≤ ((c+1:ℕ):ℝ) := by push_cast; linarith
      exact ⟨ht.1.trans bigger,ht.2.1,ht.2.2.trans (div_le_div_of_nonneg_right bigger (by linarith))⟩
    · rintro ⟨⟨pos,sm,divg⟩,c,rates⟩
      exact ⟨pos,sm,divg,(c+1:ℕ),by positivity,rates⟩
  rw [eq]
  apply vm.inter
  simp only [eventually_atTop,ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion (fun c ↦ MeasurableSet.iUnion (fun N ↦ MeasurableSet.iInter (fun t ↦
    MeasurableSet.iInter (fun _ : N ≤ t ↦ pm c t))))

/-- One deterministic inner-count schedule and one probability on outer step
schedules give the two rates on every fixed sample almost surely. -/
theorem prescribed_recovery (Q : ℝ[X]) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M) (hq : 0 < Q.eval 0)
    (hp : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Ioc 0 M) (Ioc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) 1)), Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (fun y : ℝ ↦ y*Q.eval (y^2))^[i] s) atTop (𝓝 μ)) :
    PrescribedRecovery (fun s ↦ s*Q.eval (s^2)) ε μ := by
  classical
  let p (s : ℝ) := s*Q.eval (s^2)
  let goodAt (s : ℝ) := Tendsto (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)
  let E := {s ∈ Ioo (0:ℝ) 1 | ¬goodAt s}
  have null : volume E=0 := by
    have hg : ∀ᵐ s ∂volume, s ∈ Ioo (0:ℝ) 1 → goodAt s := (ae_restrict_iff' measurableSet_Ioo).mp good
    simpa only [ae_iff,not_imp] using hg
  let P : Plans p I ε μ := fun b ↦ Classical.choice (stagePlan_exists Q I hε hμ hM hq hp hn hi null
    (fun _ h ↦ h.1.1) (fun s hs no ↦ Classical.byContradiction (fun bad ↦ no ⟨hs,bad⟩)) b (mainSize_pos b) (tol_pos b))
  let ν (b : ℕ) := (P b).law.toMeasure
  let law := Measure.infinitePi ν
  have meas := drawStep_measurable P
  refine ⟨sharedCount P,sharedCount_increases P,law.map (drawStep P),
    Measure.isProbabilityMeasure_map_iff meas.aemeasurable |>.mpr inferInstance,?_⟩
  intro m r n A sep w
  obtain ⟨g,hg,ho⟩ := spectralOptimum_exists sep
  have maps : MapsTo p (Icc 0 M) (Icc 0 M) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · simp [←hx0,p,zero_le_one.trans hM]
    · exact ⟨(hp ⟨hx0,hx.2⟩).1.le,(hp ⟨hx0,hx.2⟩).2⟩
  have ae : ∀ᵐ η ∂law.map (drawStep P), ScheduleRecovery p A w ε μ g (sharedCount P) η := by
    apply (ae_map_iff meas.aemeasurable (measurable_success Q A w hε μ g (sharedCount P))).mpr
    filter_upwards [prescribed_sample_rates P A w hε hμ hM maps hn hg ho] with ω hw
    exact ⟨drawStep_pos P ω,drawStep_zero P ω,drawClock_diverges P ω,hw⟩
  let _ : IsProbabilityMeasure (law.map (drawStep P)) := Measure.isProbabilityMeasure_map_iff meas.aemeasurable |>.mpr inferInstance
  exact ⟨g,hg,ho,ae,ae.exists⟩

end MuonMargin
