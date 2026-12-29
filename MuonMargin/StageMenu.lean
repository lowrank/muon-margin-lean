module

public import MuonMargin.MeanError
public import MuonMargin.TrialAverage
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # A single menu for all sample shapes in a stage -/

@[expose] public section
open Filter Set MeasureTheory Polynomial ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 500000
namespace MuonMargin

/-- Dimension, column dimension, and number of examples minus one. -/
abbrev Shape (b : ℕ) := Fin (b+1) × Fin (b+1) × Fin (b+1)
abbrev StageRaw (m r n : ℕ) :=
  (Fin (n+1) → FMatrix m r) × FMatrix m r × FMatrix m r × ℝ

/-- A feasible margin witness is included so the same compact set covers the
true optimum without invoking continuity of maximizers. -/
def stageSet (b m r n : ℕ) : Set (StageRaw m r n) :=
  {x | ‖x‖ ≤ ((b:ℝ)+1)^2 ∧ opNorm x.2.2.1 ≤ 1 ∧
    ((b:ℝ)+1)⁻¹ ≤ x.2.2.2 ∧ ∀ i, x.2.2.2 ≤ inner ℝ (x.1 i) x.2.2.1}

private theorem compact_stageSet (b m r n : ℕ) : IsCompact (stageSet b m r n) := by
  have op : Continuous (fun w : FMatrix m r ↦ opNorm w) :=
    continuous_norm.comp (asOperator m r).continuous_of_finiteDimensional
  have closed : IsClosed (stageSet b m r n) := by
    unfold stageSet
    apply (isClosed_le continuous_norm continuous_const).inter
    apply (isClosed_le (op.comp continuous_snd.snd.fst) continuous_const).inter
    apply (isClosed_le continuous_const continuous_snd.snd.snd).inter
    change IsClosed {x : StageRaw m r n | ∀ i, x.2.2.2 ≤ inner ℝ (x.1 i) x.2.2.1}
    rw [ofPred_forall]
    exact isClosed_iInter (fun i ↦ isClosed_le continuous_snd.snd.snd
      (((continuous_apply i).comp continuous_fst).inner continuous_snd.snd.fst))
  exact (isCompact_closedBall (0 : StageRaw m r n) (((b:ℝ)+1)^2)).of_isClosed_subset closed
    (fun x hx ↦ by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1)

abbrev StageFiber (b : ℕ) (s : Shape b) := stageSet b s.1.val s.2.1.val s.2.2.val
instance (b : ℕ) (s : Shape b) : CompactSpace (StageFiber b s) :=
  isCompact_iff_compactSpace.mp (compact_stageSet ..)

abbrev StageSpace (b : ℕ) := Σ s : Shape b, StageFiber b s

/-- The common count is b, with n+1 equal preparatory steps and a main
phase drawn from the k-th set. -/
structure Trial (b : ℕ) (δ : ℝ) where
  duration : ℝ
  ndx : ℕ
  index : ℕ
  positive : 0 < duration
  small : duration < δ
  large : b ≤ index

noncomputable def trialError (Q : ℝ[X]) (I : ℕ → Finset ℕ) (ε μ : ℝ) (b N k : ℕ) (u : ℝ)
    (x : StageSpace b) : ℝ :=
  let y := x.2.val
  let p (s : ℝ) := s*Q.eval (s^2)
  meanError p y.1 ε μ y.2.2.2 (I k) (fixedPreparation p y.1 ε b y.2.1 (u/(N+1:ℕ)) (N+1))

theorem trialError_continuous (Q : ℝ[X]) (I : ℕ → Finset ℕ) {ε : ℝ} (hε : 0 < ε)
    (μ : ℝ) (b N k : ℕ) :
    Continuous (fun z : StageSpace b × ℝ ↦ trialError Q I ε μ b N k z.2 z.1) := by
  let H := Homeomorph.sigmaProdDistrib (X := fun s : Shape b ↦ ↥(StageFiber b s)) (Y := ℝ)
  let f := fun z : StageSpace b × ℝ ↦ trialError Q I ε μ b N k z.2 z.1
  have hc : Continuous (f ∘ H.symm) := by
    apply continuous_sigma
    intro s
    have inc : Continuous (fun x : StageFiber b s × ℝ ↦ x.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have da (i) := (continuous_apply i).comp inc.fst
    exact continuous_mean_error Q da
      (continuous_preparation Q da inc.snd.fst (continuous_snd.div_const _) hε b (N+1))
      inc.snd.snd.snd hε μ (I k)
  simpa [Function.comp_def] using hc.comp H.continuous

private theorem trialError_bounded (Q : ℝ[X]) (I : ℕ → Finset ℕ) {ε μ M : ℝ} (hε : 0 < ε)
    (hμ : 0 < μ) (hM : 1 ≤ M) (maps : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Icc 0 M) (Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (b : ℕ) :
    ∃ B : ℝ, ∀ N k (x : StageSpace b) u, 0 ≤ trialError Q I ε μ b N k u x ∧
      trialError Q I ε μ b N k u x ≤ B := by
  let R := ((b:ℝ)+1)^2
  let C := ((b:ℝ)+1)*M
  have hR : 0 ≤ R := sq_nonneg _
  refine ⟨C+μ*R+R*C,?_⟩
  intro N k x u
  let y := x.2.val
  have ub : ‖y‖ ≤ R := x.2.property.1
  have hA (i) : ‖y.1 i‖ ≤ R := (norm_le_pi_norm _ i).trans ((norm_fst_le y).trans ub)
  have hg : |y.2.2.2| ≤ R :=
    (norm_snd_le y.2.2).trans ((norm_snd_le y.2).trans ((norm_snd_le y).trans ub))
  have bd := meanError_bounds (fun s : ℝ ↦ s*Q.eval (s^2)) y.1 (g:=y.2.2.2) hε hM maps hμ.le hA (I k) (hn k)
    (fixedPreparation (fun s : ℝ ↦ s*Q.eval (s^2)) y.1 ε b y.2.1 (u/(N+1:ℕ)) (N+1))
  have dim : (x.1.2.1.val:ℝ) ≤ b := by exact_mod_cast (Nat.le_of_lt_succ x.1.2.1.isLt)
  have rt : Real.sqrt (x.1.2.1.val:ℝ) ≤ b+1 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) b,sq_nonneg (b:ℝ)]
  have mc := mul_le_mul_of_nonneg_right rt (zero_le_one.trans hM)
  rw [abs_mul,abs_of_pos hμ] at bd
  exact ⟨bd.1,bd.2.trans (add_le_add (add_le_add mc (mul_le_mul_of_nonneg_left hg hμ.le))
    (mul_le_mul_of_nonneg_left mc hR))⟩

theorem stage_menu (Q : ℝ[X]) (I : ℕ → Finset ℕ) {ε μ M : ℝ} (hε : 0 < ε)
    (hμ : 0 < μ) (hM : 1 ≤ M) (hq : 0 < Q.eval 0)
    (hp : MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Ioc 0 M) (Ioc 0 M))
    (hn : ∀ k, (I k).Nonempty) {E : Set ℝ} (null : volume E = 0) (ep : ∀ s ∈ E, 0 < s)
    (good : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ E → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (fun u : ℝ ↦ u*Q.eval (u^2))^[i] s) atTop (𝓝 μ))
    (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Trial b δ), ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ x : StageSpace b, ∑ i, w i * trialError Q I ε μ b i.val.ndx i.val.index i.val.duration x < δ := by
  classical
  let p (s : ℝ) := s*Q.eval (s^2)
  have maps : MapsTo p (Icc 0 M) (Icc 0 M) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with eq | lt
    · simp [← eq,p,hM.trans' zero_le_one]
    · exact ⟨(hp ⟨lt,hx.2⟩).1.le,(hp ⟨lt,hx.2⟩).2⟩
  let τ := ProbabilityTheory.cond (volume : Measure ℝ) (Ioo 0 δ)
  have τp : IsProbabilityMeasure τ := cond_isProbabilityMeasure_of_finite
    (by simpa [Real.volume_Ioo] using hδ) (by simp [Real.volume_Ioo])
  let _ := τp
  let _ : MeasurableSpace (StageSpace b) := borel _
  let _ : BorelSpace (StageSpace b) := ⟨rfl⟩
  by_cases nonempty : Nonempty (StageSpace b)
  · let _ := nonempty
    let e (a : Trial b δ) : C(StageSpace b, ℝ) := ⟨trialError Q I ε μ b a.ndx a.index a.duration,
      (trialError_continuous Q I hε μ b a.ndx a.index).comp (f:=fun x : StageSpace b ↦ (x,a.duration)) (continuous_id.prodMk (continuous_const (y:=a.duration)))⟩
    change ∃ F : Finset (Trial b δ), ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ x, ∑ i, w i * e i.val x < δ
    refine compact_finite_menu e δ ?_
    intro ν
    obtain ⟨B,bd⟩ := trialError_bounded Q I hε hμ hM maps hn b
    have regular : ∀ᵐ x ∂(ν : Measure (StageSpace b)), ∀ᶠ N in atTop, ∀ᵐ u ∂τ,
        Tendsto (fun k ↦ trialError Q I ε μ b N k u x) atTop (𝓝 0) := by
      refine Eventually.of_forall (fun x ↦ ?_)
      let y := x.2.val
      obtain ⟨_,hv,hg,hfeas⟩ := x.2.property
      have sep : ∃ v, ∀ i, 0 < inner ℝ (y.1 i) v :=
        ⟨y.2.2.1,fun i ↦ (lt_of_lt_of_le (by positivity : 0 < ((b:ℝ)+1)⁻¹) hg).trans_le (hfeas i)⟩
      filter_upwards [fixedPreparation_regular Q y.1 sep hε hM hq hp b y.2.1 null ep] with N reg
      have rr : ∀ᵐ u ∂τ, RegularGradient y.1 ε E
          (fixedPreparation p y.1 ε b y.2.1 (u/(N+1:ℕ)) (N+1)) :=
        (cond_absolutelyContinuous (μ := (volume : Measure ℝ)) (s := Ioo 0 δ)).ae_le reg
      exact rr.mono (fun u hu ↦ meanError_tendsto p y.1 hε hμ y.2.2.1 hv hfeas I good _ hu)
    obtain ⟨N,k,hk,u,hu,small⟩ := trial_small_integral (ν : Measure (StageSpace b)) τ
      (fun n k z ↦ trialError Q I ε μ b n k z.2 z.1)
      (fun n k ↦ (trialError_continuous Q I hε μ b n k).measurable)
      (fun n k z ↦ bd n k z.1 z.2) (S := Ioo 0 δ) regular (ae_cond_mem (μ:=volume) measurableSet_Ioo) b hδ
    exact ⟨⟨u,N,k,hu.1,hu.2,hk⟩,small⟩
  · let a : Trial b δ := ⟨δ/2,0,b,half_pos hδ,half_lt_self hδ,le_refl _⟩
    refine ⟨{a},fun _ ↦ 1,fun _ ↦ zero_le_one,by simp,fun x ↦ (nonempty ⟨x⟩).elim⟩

end MuonMargin
