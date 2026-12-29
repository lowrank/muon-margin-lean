module

public import MuonMargin.StagePlan
public import MuonMargin.PathRates
public import MuonMargin.FiniteDraws

/-! # The common clock and its action on any fixed sample -/

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

noncomputable def mainSize := harmonicStep 1
noncomputable def stageTol (b : ℕ) := (mainSize b)^2

theorem mainSize_pos (b : ℕ) : 0 < mainSize b := by dsimp [mainSize,harmonicStep]; positivity
theorem mainSize_le (b : ℕ) : mainSize b ≤ 1 := by
  unfold mainSize harmonicStep; apply (div_le_iff₀ (by positivity)).mpr; simp
theorem mainSize_zero : Tendsto mainSize atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
theorem tol_pos (b : ℕ) : 0 < stageTol b := sq_pos_of_pos (mainSize_pos b)
theorem tol_le (b : ℕ) : stageTol b ≤ 1 := by
  change (mainSize b)^2 ≤ 1
  nlinarith only [mul_nonneg (mainSize_pos b).le (sub_nonneg.mpr (mainSize_le b)),mainSize_le b]
theorem tol_summable : Summable stageTol := harmonic_squares 1

variable {p : ℝ → ℝ} {I : ℕ → Finset ℕ} {ε μ : ℝ}
abbrev Plans (p : ℝ → ℝ) (I : ℕ → Finset ℕ) (ε μ : ℝ) :=
  (b : ℕ) → StagePlan p I ε μ b (mainSize b) (stageTol b)

abbrev DrawPath (P : Plans p I ε μ) := (j : ℕ) → Fin (P j).digits
noncomputable def sharedCount (P : Plans p I ε μ) := spliceStages (fun b ↦ (P b).length_pos) (fun b ↦ (P b).count)
noncomputable def drawStep (P : Plans p I ε μ) (ω : DrawPath P) :=
  spliceStages (fun b ↦ (P b).length_pos) (fun b ↦ (P b).size (ω b))
abbrev startOf (P : Plans p I ε μ) := stageStart (fun b ↦ (P b).length)
noncomputable abbrev stageIndex (P : Plans p I ε μ) := stageOf _ (fun b ↦ (P b).length_pos)

theorem sharedCount_increases (P : Plans p I ε μ) : Tendsto (sharedCount P) atTop atTop :=
  tendsto_atTop_mono (fun t ↦ (P (stageIndex P t)).large _) (stageOf_tendsto _)

theorem drawStep_measurable (P : Plans p I ε μ) : Measurable (drawStep P) := by
  apply Measurable.of_eval
  intro t
  exact (Measurable.of_discrete (f:=fun c ↦ (P (stageIndex P t)).size c (t-startOf P (stageIndex P t)))).comp
    (measurable_pi_apply _)

theorem drawStep_pos (P : Plans p I ε μ) (ω : DrawPath P) (t : ℕ) : 0 < drawStep P ω t :=
  (P (stageIndex P t)).positive _ _

theorem drawStep_zero (P : Plans p I ε μ) (ω : DrawPath P) : Tendsto (drawStep P ω) atTop (𝓝 0) := by
  have up (t) : drawStep P ω t ≤ mainSize (stageIndex P t)+2*stageTol (stageIndex P t) := by
    obtain ⟨b,i,eq,hi⟩ := slot_decompose (fun b ↦ (P b).length_pos) t
    subst t
    rw [drawStep,splice_slot _ _ _ _ hi,stageIndex,stageOf_slot (fun b ↦ (P b).length_pos) b i hi]
    exact (Finset.single_le_sum (f:=(P b).size (ω b)) (fun j _ ↦ ((P b).positive _ j).le)
      (Finset.mem_range.mpr hi)).trans ((P b).mass _).2
  have tiny : Tendsto (fun b ↦ mainSize b+2*stageTol b) atTop (𝓝 0) := by
    simpa [stageTol] using mainSize_zero.add ((mainSize_zero.pow 2).const_mul 2)
  exact squeeze_zero (fun t ↦ (drawStep_pos P ω t).le) up (tiny.comp (stageOf_tendsto _))

theorem drawClock_stage (P : Plans p I ε μ) (ω : DrawPath P) (b : ℕ) :
    elapsed mainSize b ≤ elapsed (drawStep P ω) (startOf P b) ∧
    elapsed (drawStep P ω) (startOf P b) ≤ elapsed mainSize b+2*elapsed stageTol b ∧
    elapsed (drawStep P ω) (startOf P b) ≤ 3*(b:ℝ) := by
  induction b with
  | zero => simp [startOf,stageStart,elapsed]
  | succ b ih =>
    rw [show startOf P (b+1)=startOf P b+(P b).length by rfl,drawStep,elapsed_stage _ _ _ _ le_rfl]
    rw [elapsed_succ,elapsed_succ,Nat.cast_succ]
    obtain ⟨lo,hi⟩ := (P b).mass (ω b)
    simp only [drawStep,startOf] at ih
    constructor
    · linarith only [ih.1,lo]
    · constructor
      · linarith only [ih.2.1,hi]
      · linarith only [ih.2.2,hi,mainSize_le b,tol_le b]

theorem drawClock_slot (P : Plans p I ε μ) (ω : DrawPath P) {b i : ℕ} (hi : i ≤ (P b).length) :
    elapsed mainSize b ≤ elapsed (drawStep P ω) (startOf P b+i) ∧
    elapsed (drawStep P ω) (startOf P b+i) ≤ elapsed mainSize b + (2*(∑' b, stageTol b)+3) := by
  have bounds := drawClock_stage P ω b
  have upper := ((elapsed_mono (fun j ↦ ((P b).positive (ω b) j).le)) hi).trans ((P b).mass _).2
  have plus : 0 ≤ elapsed ((P b).size (ω b)) i := Finset.sum_nonneg (fun j _ ↦ ((P b).positive _ j).le)
  have tail := tol_summable.sum_le_tsum (Finset.range b) (fun j _ ↦ (tol_pos j).le)
  rw [drawStep,elapsed_stage _ _ _ _ hi]
  simp only [drawStep,startOf] at bounds
  change elapsed stageTol b ≤ _ at tail
  constructor <;> linarith only [bounds.1,bounds.2.1,plus,upper,mainSize_le b,tol_le b,tail]

theorem drawClock_diverges (P : Plans p I ε μ) (ω : DrawPath P) : Tendsto (elapsed (drawStep P ω)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun t ↦ elapsed mainSize (stageIndex P t)) _ ((harmonic_tendsto zero_lt_one).comp (stageOf_tendsto _))
  intro t
  obtain ⟨b,i,eq,hi⟩ := slot_decompose (fun b ↦ (P b).length_pos) t
  subst t
  rw [stageIndex,stageOf_slot (fun b ↦ (P b).length_pos) b i hi]
  exact (drawClock_slot P ω hi.le).1

variable {m r n : ℕ}

noncomputable def stageMatrix (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) (b : ℕ) (ω : DrawPath P) :=
  polynomialRun p A w ε (sharedCount P) (drawStep P ω) (startOf P b)

theorem stageMatrix_succ (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) (b : ℕ) (ω : DrawPath P) :
    stageMatrix P A w (b+1) ω = polynomialRun p A (stageMatrix P A w b ω) ε
      (P b).count ((P b).size (ω b)) (P b).length := run_stage _ _ _ _ _ _ _ b _ le_rfl

theorem stageMatrix_past (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) (b : ℕ) : Past b (stageMatrix P A w b) := by
  induction b with
  | zero => intro _ _ _; rfl
  | succ b ih =>
    intro u v he
    rw [stageMatrix_succ,stageMatrix_succ,ih u v (fun j hj ↦ he j (by omega)),he b (by omega)]

def Fits (b : ℕ) (A : Fin (n+1) → FMatrix m r) (w v : FMatrix m r) (g : ℝ) :=
  m ≤ b ∧ r ≤ b ∧ n ≤ b ∧ (A,w,v,g) ∈ stageSet b m r n

theorem eventually_fits (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r)
    (w v : FMatrix m r) {M g : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (maps : MapsTo p (Icc 0 M) (Icc 0 M))
    (hg : 0 < g) (hv : opNorm v ≤ 1) (feas : ∀ i, g ≤ inner ℝ (A i) v) :
    ∀ᶠ b in atTop, ∀ ω : DrawPath P, Fits b A (stageMatrix P A w b ω) v g := by
  let C := Real.sqrt r*M
  have cp : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hM)
  let T := ‖A‖+‖w‖+‖v‖+|g|+3*C+g⁻¹+1
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop r,eventually_ge_atTop n,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop T] with b bm br bn big
  intro ω
  have d := run_distance p A hε hM maps w (sharedCount P) (drawStep P ω) (fun t ↦ (drawStep_pos P ω t).le) (startOf P b)
  have W : ‖stageMatrix P A w b ω‖ ≤ ‖stageMatrix P A w b ω-w‖+‖w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (stageMatrix P A w b ω-w) w
  have B := mul_le_mul_of_nonneg_left (drawClock_stage P ω b).2.2 cp
  have large : ‖w‖+3*C*b ≤ ((b:ℝ)+1)^2 := by
    dsimp only [T] at big
    have t : 3*C ≤ b := by linarith [norm_nonneg A,norm_nonneg w,norm_nonneg v,abs_nonneg g,inv_pos.mpr hg]
    nlinarith only [big,mul_nonneg (sub_nonneg.mpr t) (Nat.cast_nonneg (α:=ℝ) b),norm_nonneg A,norm_nonneg v,
      abs_nonneg g,cp,inv_pos.mpr hg,Nat.cast_nonneg (α:=ℝ) b]
  have raw : ‖(A,stageMatrix P A w b ω,v,g)‖ ≤ ((b:ℝ)+1)^2 := by
    simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    dsimp only [T] at big
    change ‖stageMatrix P A w b ω-w‖ ≤ C*elapsed (drawStep P ω) (startOf P b) at d
    refine ⟨?_,⟨by linarith only [W,d,B,large],?_,?_⟩⟩ <;>
      nlinarith [norm_nonneg A,norm_nonneg w,norm_nonneg v,abs_nonneg g,inv_pos.mpr hg,sq_nonneg (b:ℝ)]
  refine ⟨bm,br,bn,raw,hv,?_,feas⟩
  apply inv_le_of_inv_le₀ hg
  dsimp only [T] at big
  linarith [norm_nonneg A,norm_nonneg w,norm_nonneg v,abs_nonneg g]

end MuonMargin
