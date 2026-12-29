module

public import MuonMargin.PrescribedClock
public import MuonMargin.CenteredDraws

/-! # The training rates under the common law -/

@[expose] public section
open Filter Set MeasureTheory
open scoped Topology
namespace MuonMargin

variable {p : ℝ → ℝ} {I : ℕ → Finset ℕ} {ε μ : ℝ} {m r n : ℕ}

theorem lift_endpoint_rates (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) (ω : DrawPath P) {M g : ℝ} (hε : 0 < ε) (hM : 1 ≤ M)
    (maps : MapsTo p (Icc 0 M) (Icc 0 M)) (hμ : 0 < μ) (hg : 0 < g) (ho : SpectralOptimum A g)
    (est : ∃ B L : ℝ, ∀ b, opNorm (stageMatrix P A w b ω) ≤ μ*elapsed mainSize b+B ∧
      Real.log (loss A 1 (stageMatrix P A w b ω)) ≤ -μ*g*elapsed mainSize b+L) :
    RecoveryRate A (polynomialRun p A w ε (sharedCount P) (drawStep P ω)) (drawStep P ω) μ g := by
  obtain ⟨B,L,ub⟩ := est
  let C := Real.sqrt r*M
  let R := nuclearRadius A
  have cp : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hM)
  have rp : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  let T := 2*(∑' b, stageTol b)+3
  apply recovery_of_log_norm hg hμ ho (drawClock_diverges P ω) (B:=L+3*R*C+μ*g*T) (D:=B+3*C)
  apply Eventually.of_forall
  intro t
  obtain ⟨b,i,eq,hi⟩ := slot_decompose (fun b ↦ (P b).length_pos) t
  let W := polynomialRun p A w ε (sharedCount P) (drawStep P ω) t
  let V := stageMatrix P A w b ω
  have part : W=polynomialRun p A V ε (P b).count ((P b).size (ω b)) i := by
    dsimp only [W]; rw [eq]; exact run_stage _ _ _ _ _ _ _ _ _ hi.le
  have dist : ‖W-V‖ ≤ 3*C := by
    rw [part]
    have a := run_distance p A hε hM maps V (P b).count ((P b).size (ω b)) (fun j ↦ ((P b).positive _ j).le) i
    have lo := ((elapsed_mono (fun j ↦ ((P b).positive (ω b) j).le)) hi.le).trans ((P b).mass _).2
    have three : elapsed ((P b).size (ω b)) i ≤ 3 := by linarith only [lo,mainSize_le b,tol_le b]
    exact a.trans ((mul_le_mul_of_nonneg_left three cp).trans_eq (mul_comm ..))
  have up : opNorm W ≤ opNorm V+3*C := by
    have s := norm_add_le (asOperator m r V) (asOperator m r (W-V))
    rw [← map_add,add_sub_cancel] at s
    exact s.trans (add_le_add_right ((operator_frobenius (W-V)).1.trans dist) _)
  obtain ⟨low,high⟩ := drawClock_slot P ω hi.le
  rw [←eq] at low high
  have hm := mul_le_mul_of_nonneg_left low hμ.le
  have hh := mul_le_mul_of_nonneg_left high (mul_nonneg hμ.le hg.le)
  have lb := logLoss_move A V W
  have du := mul_le_mul_of_nonneg_left dist rp
  obtain ⟨vo,vl⟩ := ub b
  change opNorm V ≤ _ at vo
  change Real.log (loss A 1 V) ≤ _ at vl
  change _ ≤ -Real.log (loss A 1 W) ∧ opNorm W ≤ _
  change elapsed (drawStep P ω) t ≤ elapsed mainSize b+T at high
  change μ*g*elapsed (drawStep P ω) t ≤ μ*g*(elapsed mainSize b+T) at hh
  dsimp only [R] at du lb ⊢
  constructor <;> linarith only [up,hm,hh,lb,du,vo,vl]

theorem phase_sum_zero (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) (ε : ℝ)
    (J : Finset ℕ) (hj : J.Nonempty) (v : FMatrix m r) :
    ∑ j ∈ J, (polynomialUpdate p A ε j v - meanUpdate p A ε J v)=0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,meanUpdate,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.mpr hj).ne'),one_smul,sub_self]

private theorem stage_error_fields (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r)
    (w v : FMatrix m r) (g : ℝ) (b : ℕ) (fits : Fits b A w v g) :
    let s := P b
    (∫ c, meanError p A ε μ g (I (s.trial c).index) (trialPoint p A ε w (s.trial c)) ∂s.law.toMeasure) ≤ stageTol b ∧
    ∀ c, let V := trialPoint p A ε w (s.trial c)
      ‖polynomialRun p A w ε s.count (s.size c) s.length-(V+mainSize b • polynomialUpdate p A ε (s.phase c) V)‖ ≤ stageTol b := by
  obtain ⟨bm,br,bn,inSet⟩ := fits
  let x : StageSpace b := ⟨(⟨m,by omega⟩,⟨r,by omega⟩,⟨n,by omega⟩),⟨(A,w,v,g),inSet⟩⟩
  exact ⟨(P b).small x,(P b).close x⟩

theorem prescribed_sample_rates (P : Plans p I ε μ) (A : Fin (n+1) → FMatrix m r) (w : FMatrix m r)
    {M g : ℝ} (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M) (maps : MapsTo p (Icc 0 M) (Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hg : 0 < g) (ho : SpectralOptimum A g) :
    ∀ᵐ ω ∂Measure.infinitePi (fun b ↦ (P b).law.toMeasure),
      RecoveryRate A (polynomialRun p A w ε (sharedCount P) (drawStep P ω)) (drawStep P ω) μ g := by
  classical
  let _ (b : ℕ) : Nonempty (Fin (P b).digits) := Fin.pos_iff_nonempty.mp (P b).digit_pos
  let ν (b : ℕ) := (P b).law.toMeasure
  let C := Real.sqrt r*M
  let R := nuclearRadius A
  have cp : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hM)
  have rp : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  let W := stageMatrix P A w
  let V (b : ℕ) (ω : DrawPath P) (a : Trial b (stageTol b)) := trialPoint p A ε (W b ω) a
  let U (b : ℕ) (ω : DrawPath P) (a : Trial b (stageTol b)) (j : ℕ) := polynomialUpdate p A ε j (V b ω a)
  let D (b : ℕ) (ω : DrawPath P) (a : Trial b (stageTol b)) := meanUpdate p A ε (I a.index) (V b ω a)
  let X (b : ℕ) (ω : DrawPath P) (c : Fin (P b).digits) := U b ω ((P b).trial c) ((P b).phase c)-D b ω ((P b).trial c)
  let Y (b : ℕ) (ω : DrawPath P) (c : Fin (P b).digits) := inner ℝ (meanData A 1 (V b ω ((P b).trial c))) (X b ω c)
  let e (b : ℕ) (ω : DrawPath P) (c : Fin (P b).digits) :=
    meanError p A ε μ g (I ((P b).trial c).index) (V b ω ((P b).trial c))
  have pW := stageMatrix_past P A w
  have pX (b c) : Past b (fun ω ↦ X b ω c) := fun u v eq ↦ by simp only [X,U,D,V,W,pW b u v eq]
  have pY (b c) : Past b (fun ω ↦ Y b ω c) := fun u v eq ↦ by simp only [Y,X,U,D,V,W,pW b u v eq]
  have pe (b c) : Past b (fun ω ↦ e b ω c) := fun u v eq ↦ by simp only [e,V,W,pW b u v eq]
  have uBound (b ω a j) : ‖U b ω a j‖ ≤ C := (operator_frobenius _).2.trans
    (mul_le_mul_of_nonneg_left (polynomialUpdate_bound A p hε hM maps _ _) (Real.sqrt_nonneg _))
  have dBound (b ω a) : ‖D b ω a‖ ≤ C := meanUpdate_norm_le p A hε hM maps _ (hn _) _
  have xBound (b ω c) : ‖X b ω c‖ ≤ 2*C := (norm_sub_le ..).trans
    (by linarith only [uBound b ω ((P b).trial c) ((P b).phase c),dBound b ω ((P b).trial c)])
  have yBound (b ω c) : ‖Y b ω c‖ ≤ R*(2*C) := (abs_real_inner_le_norm ..).trans
    (mul_le_mul (mean_upper (norm_le_nuclearRadius A) 1 _) (xBound b ω c) (norm_nonneg _) rp)
  have center (b ω) (z : Trial b (stageTol b) → FMatrix m r) :
      (∫ c, inner ℝ (z ((P b).trial c)) (X b ω c) ∂ν b)=0 := by
    apply (P b).centered (fun a j ↦ inner ℝ (z a) (U b ω a j-D b ω a))
    intro a
    rw [← inner_sum,phase_sum_zero p A ε _ (hn _) _,inner_zero_right]
  have zbd := centered_draws_bounded ν mainSize (harmonic_squares 1) X pX (fun b ω v ↦ center b ω (fun _ ↦ v)) xBound
  have qbd := centered_draws_bounded ν mainSize (harmonic_squares 1) Y pY (fun b ω v ↦ by
    have id (c) : inner ℝ v (Y b ω c)=inner ℝ (v • meanData A 1 (V b ω ((P b).trial c))) (X b ω c) := by
      simp [Y,real_inner_smul_left,mul_comm]
    simpa only [id] using center b ω (fun a ↦ v • meanData A 1 (V b ω a))) yBound
  obtain ⟨v,hv,fea⟩ := ho.1
  have fit := eventually_fits P A w v hε hM maps hg hv fea
  have ep (b ω c) : 0 ≤ e b ω c := add_nonneg (le_max_right ..) (le_max_right ..)
  have ePast (b) : Past (b+1) (fun ω ↦ e b ω (ω b)) := fun u v eq ↦ by
    have x : e b u (u b)=e b v (u b) := pe b (u b) u v (fun j hj ↦ eq j (by omega))
    change e b u (u b)=e b v (v b)
    rw [x,eq b (by omega)]
  have sm : Summable (fun b ↦ ∫ ω, e b ω (ω b) ∂Measure.infinitePi ν) := by
    apply tol_summable.of_norm_bounded_eventually_nat
    filter_upwards [fit] with b hf
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun ω ↦ ep b ω (ω b))),integral_next_draw ν b _ (pe b)]
    have pre : Past b (fun ω ↦ ∫ c, e b ω c ∂ν b) := fun u v eq ↦ by
      simp only [fun c ↦ show e b u c=e b v c from pe b c u v eq]
    have le := integral_mono (pre.integrable (Measure.infinitePi ν)) (integrable_const (stageTol b))
      (fun ω ↦ (stage_error_fields P A (W b ω) v g b (hf ω)).1)
    simpa using le
  have ae := ae_summable_nonneg (Measure.infinitePi ν) (fun b ω ↦ e b ω (ω b))
    (fun b ↦ (ePast b).integrable _) (fun b ω ↦ ep b ω (ω b)) sm
  filter_upwards [zbd,qbd,ae] with ω zBound qBound es
  apply lift_endpoint_rates P A w ω hε hM maps hμ hg ho
  let a (b) := (P b).trial (ω b)
  let j (b) := (P b).phase (ω b)
  apply path_endpoint_bounds A (fun b ↦ W b ω) (fun b ↦ V b ω (a b)) (fun b ↦ U b ω (a b) (j b))
    (fun b ↦ D b ω (a b)) (fun b ↦ partialDraw mainSize X b ω) (fun b ↦ partialDraw mainSize Y b ω)
    mainSize stageTol (fun b ↦ e b ω (ω b)) μ g C cp (fun b ↦ ⟨(mainSize_pos b).le,mainSize_le b⟩)
    mainSize_zero (harmonic_squares 1) (fun b ↦ (tol_pos b).le) tol_summable (fun b ↦ ep b ω _) es
    (fit.mono (fun b hf ↦ by rw [show W (b+1) ω=_ from stageMatrix_succ P A w b ω]; exact (stage_error_fields P A _ v g b (hf ω)).2 _))
    ?_ (fun b ↦ uBound b ω (a b) (j b)) ?_ (fun b ↦ partialDraw_succ ..) (fun b ↦ partialDraw_succ ..)
    zBound qBound
  · intro b
    let N := (a b).ndx+1
    let sz := (a b).duration/(N:ℝ)
    have np : 0 < N := Nat.succ_pos _
    have hp : 0 ≤ sz := div_nonneg (a b).positive.le (Nat.cast_nonneg _)
    have dist := run_distance p A hε hM maps (W b ω) (fun _ ↦ b) (fun _ ↦ sz) (fun _ ↦ hp) N
    have eq : elapsed (fun _ ↦ sz) N = (a b).duration := by simp [elapsed,sz,nsmul_eq_mul]; field_simp [(Nat.cast_pos (α:=ℝ).mpr np).ne']
    exact dist.trans (by rw [eq]; exact mul_le_mul_of_nonneg_left (a b).small.le cp)
  · intro b
    let o := opNorm (D b ω (a b))-μ
    let l := μ*g-inner ℝ (meanData A 1 (V b ω (a b))) (D b ω (a b))
    have eq : e b ω (ω b)=max o 0+max l 0 := rfl
    have oo := le_max_left o 0
    have ll := le_max_left l 0
    have op := le_max_right o 0
    have lp := le_max_right l 0
    dsimp only [o,l] at eq oo ll op lp
    constructor <;> linarith only [eq,oo,ll,op,lp]

end MuonMargin
