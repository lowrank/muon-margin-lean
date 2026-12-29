module

public import MuonMargin.StartRegular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Full deterministic feedback under an almost-everywhere scalar hypothesis -/

public section
open Set Filter MeasureTheory
open scoped Topology
namespace MuonMargin

variable {m r n : ℕ}

private theorem regular_tail (A : Fin (n+1) → FMatrix m r) (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) {ε μ M g : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hM : 1 ≤ M) (hm : MapsTo p (Icc 0 M) (Icc 0 M)) (hg : 0 < g) (ho : SpectralOptimum A g)
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    {E : Set ℝ} (null : volume E = 0)
    (good : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ E → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ))
    (w₀ : FMatrix m r) (start : RegularGradient A ε E w₀) :
    ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ, Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto (elapsed η) atTop atTop ∧
      RecoveryRate A (polynomialRun p A w₀ ε K η) η μ g := by
  classical
  let J := nuclearRadius A*(Real.sqrt r*M)
  have hJ : 0 ≤ J := mul_nonneg ((norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0))
    (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hM))
  let h := (1+J)⁻¹
  have den : 0 < 1+J := by linarith
  have hp : 0 < h := inv_pos.mpr den
  have hub : h ≤ 1 := by dsimp [h]; rw [inv_le_one₀ den]; linarith
  let lo := harmonicStep (h/2)
  let hiStep := harmonicStep h
  have loPos (t : ℕ) : 0 < lo t := div_pos (half_pos hp) (by positivity)
  have bounds (t : ℕ) : lo t < hiStep t := div_lt_div_of_pos_right (half_lt_self hp) (by positivity)
  have hiBound (t : ℕ) : hiStep t ≤ h := div_le_self hp.le (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  let W := {w : FMatrix m r // RegularGradient A ε E w}
  let E' (w : W) (i : ℕ) := polynomialUpdate p A ε i w.val
  let mean (w : W) := meanData A 1 w.val
  have proposal (t : ℕ) (w : W) (Z : FMatrix m r) (q : ℝ) :
      ∃ i : ℕ, ∃ a : ℝ, ∃ D : FMatrix m r, t ≤ i ∧ a ∈ Ioo (lo t) (hiStep t) ∧
        RegularGradient A ε E (w.val+a • E' w i) ∧ opNorm D ≤ μ+a ∧
        μ*g-a ≤ inner ℝ (mean w) D ∧
        inner ℝ Z (E' w i-D) + q*inner ℝ (mean w) (E' w i-D) ≤ 0 := by
    have inp := scalar_input A w.val hε
    obtain ⟨k,hk,hm₁,hm₂⟩ := ready_at_regular_inputs A p I w.val (ε:=ε) hμ (loPos t) ho
      (fun j hj ↦ good _ ⟨mul_pos inp.1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj)),inp.2 j⟩
        (regular_input w.property j)) t
    obtain ⟨i,him,bal⟩ := exists_balanced_count (hn k) (E' w) Z (mean w) q
    obtain ⟨a,ha,hreg⟩ := exists_regular_step A hs hε null w.val (E' w i) w.property (bounds t)
    exact ⟨i,a,_,hk.trans (hi k i him),ha,hreg,hm₁.trans (by linarith [ha.1]),
      le_trans (by linarith [ha.1]) hm₂,bal⟩
  choose index step D index_bound step_bound regular norm_bound score_bound selected using proposal
  let State := W × FMatrix m r × ℝ
  let advance (t : ℕ) (x : State) : State :=
    let i := index t x.1 x.2.1 x.2.2
    let a := step t x.1 x.2.1 x.2.2
    let V := E' x.1 i - D t x.1 x.2.1 x.2.2
    (⟨x.1.val+a • E' x.1 i,regular t x.1 x.2.1 x.2.2⟩,
      x.2.1+a • V,x.2.2+a*inner ℝ (mean x.1) V)
  let x : ℕ → State := Nat.rec (⟨w₀,start⟩,0,0) advance
  let K t := index t (x t).1 (x t).2.1 (x t).2.2
  let η t := step t (x t).1 (x t).2.1 (x t).2.2
  have bnd (t : ℕ) : η t ∈ Ioo (lo t) (hiStep t) := step_bound t _ _ _
  have pos (t : ℕ) : 0 < η t := (loPos t).trans (bnd t).1
  have upper (t : ℕ) := (bnd t).2.le.trans (hiBound t)
  have divg : Tendsto (elapsed η) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ Finset.sum_le_sum (fun i _ ↦ (bnd i).1.le))
      (harmonic_tendsto (half_pos hp))
  have vanish : Tendsto hiStep atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have squares := Summable.of_nonneg_of_le (fun i ↦ sq_nonneg (η i))
    (fun i ↦ pow_le_pow_left₀ (pos i).le (bnd i).2.le 2) (harmonic_squares h)
  have run (t : ℕ) : polynomialRun p A w₀ ε K η t = (x t).1.val := by
    induction t with | zero => rfl | succ t ih => rw [polynomialRun,ih]
  refine ⟨K,η,tendsto_atTop_mono (fun t ↦ index_bound t _ _ _) tendsto_id,pos,
    squeeze_zero (fun i ↦ (pos i).le) (fun i ↦ (bnd i).2.le) vanish,divg,?_⟩
  rw [show polynomialRun p A w₀ ε K η = _ from funext run]
  apply rates_of_feedback A _ (fun t ↦ E' (x t).1 (K t))
    (fun t ↦ D t (x t).1 (x t).2.1 (x t).2.2) (fun t ↦ (x t).2.1) (fun t ↦ (x t).2.2) η
    hμ hg ho (zero_le_one.trans hM) (fun t ↦ ⟨(pos t).le,(upper t).trans hub⟩) divg squares
  · intro t
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right (upper t) hJ).trans
    change (1+J)⁻¹*J ≤ 1
    rw [inv_mul_eq_div,div_le_one den]; linarith
  · exact fun t ↦ polynomialUpdate_bound A p hε hM hm _ _
  · exact fun t ↦ ⟨norm_bound t _ _ _,score_bound t _ _ _⟩
  · exact fun _ ↦ rfl
  · rfl
  · rfl
  · exact fun _ ↦ rfl
  · exact fun _ ↦ rfl
  · exact fun t ↦ selected t _ _ _

/-- Attach a finite preliminary schedule to an infinite training schedule. -/
@[expose] def prepend {α : Type*} (N : ℕ) (initial tail : ℕ → α) (t : ℕ) : α :=
  if t < N then initial t else tail (t-N)

theorem prepend_add {α : Type*} (N : ℕ) (first tail : ℕ → α) (t : ℕ) :
    prepend N first tail (N+t) = tail t := by simp [prepend]

theorem tendsto_prepend {α : Type*} (N : ℕ) (first tail : ℕ → α) {l : Filter α}
    (h : Tendsto tail atTop l) : Tendsto (prepend N first tail) atTop l := by
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [Nat.add_comm _ N,prepend_add] using! h

theorem elapsed_prepend (N : ℕ) (first tail : ℕ → ℝ) (t : ℕ) :
    elapsed (prepend N first tail) (N+t) = elapsed first N + elapsed tail t := by
  rw [elapsed,Finset.sum_range_add]
  exact congrArg₂ (·+·) (Finset.sum_congr rfl
    (fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi))) (Finset.sum_congr rfl (fun i _ ↦ prepend_add ..))

theorem run_prepend (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) (w₀ : FMatrix m r) (ε : ℝ)
    (N : ℕ) (J K : ℕ → ℕ) (first tail : ℕ → ℝ) (t : ℕ) :
    polynomialRun p A w₀ ε (prepend N J K) (prepend N first tail) (N+t) =
      polynomialRun p A (polynomialRun p A w₀ ε J first N) ε K tail t := by
  have initial (i : ℕ) (hi : i ≤ N) :
      polynomialRun p A w₀ ε (prepend N J K) (prepend N first tail) i =
        polynomialRun p A w₀ ε J first i := by
    induction i with
    | zero => rfl
    | succ i ih => simp [polynomialRun, prepend, ih (Nat.le_of_succ_le hi),Nat.lt_of_succ_le hi]
  induction t with
  | zero => exact initial N le_rfl
  | succ t ih =>
    rw [Nat.add_succ, polynomialRun, prepend_add, prepend_add, ih, polynomialRun]

theorem recovery_prepend (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r) (w₀ : FMatrix m r) (ε : ℝ)
    (N : ℕ) (J K : ℕ → ℕ) (first tail : ℕ → ℝ) {μ g : ℝ} (pos : ∀ t, 0 < first t)
    (divg : Tendsto (elapsed tail) atTop atTop)
    (rate : RecoveryRate A (polynomialRun p A (polynomialRun p A w₀ ε J first N) ε K tail) tail μ g) :
    Tendsto (elapsed (prepend N first tail)) atTop atTop ∧
      RecoveryRate A (polynomialRun p A w₀ ε (prepend N J K) (prepend N first tail))
        (prepend N first tail) μ g := by
  let c := elapsed first N
  have hc : 0 ≤ c := Finset.sum_nonneg (fun i _ ↦ (pos i).le)
  constructor
  · apply (tendsto_add_atTop_iff_nat N).mp
    simp only [Nat.add_comm _ N,elapsed_prepend]
    exact tendsto_atTop_mono (fun t ↦ by linarith : ∀ t, elapsed tail t ≤ elapsed first N + elapsed tail t) divg
  obtain ⟨C,hC,hr⟩ := rate
  let D := 2*C + |μ*g*c| + 1
  have hD : 2*C ≤ D := by dsimp [D]; linarith [abs_nonneg (μ*g*c)]
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hr.and (divg.eventually_ge_atTop (c+1)))
  apply eventually_atTop.2
  refine ⟨N+T,fun t ht ↦ ?_⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ t by omega)
  have hu : T ≤ u := by omega
  obtain ⟨⟨lossBound,nonneg,margin⟩,hu'⟩ := hT u hu
  rw [run_prepend,elapsed_prepend]
  change c+1 ≤ elapsed tail u at hu'
  have hu₀ : 0 < elapsed tail u := by linarith
  constructor
  · let l := -Real.log (loss A 1 (polynomialRun p A (polynomialRun p A w₀ ε J first N) ε K tail u))
    change |l-μ*g*(c+elapsed tail u)| ≤ D
    rw [show l-μ*g*(c+elapsed tail u) = (l-μ*g*elapsed tail u)-μ*g*c by ring]
    apply (abs_sub _ _).trans
    dsimp only [D]
    change |l-μ*g*elapsed tail u| ≤ C at lossBound
    linarith
  · refine ⟨nonneg,margin.trans ?_⟩
    apply (div_le_div_iff₀ hu₀ (add_pos_of_nonneg_of_pos hc hu₀)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hD hu₀.le,
      mul_le_mul_of_nonneg_left (show c ≤ elapsed tail u by linarith) hC.le]

/-- The deterministic training theorem with the paper's Lebesgue-almost-everywhere
hypothesis. Both rates concern the actual polynomial updates from the specified start. -/
theorem feedback_recovery_ae {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M)
    (hm : Set.MapsTo p (Set.Icc 0 M) (Set.Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0:ℝ) 1)), Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)) :
    ∃ g > (0:ℝ), SpectralOptimum A g ∧ ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ,
      Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun p A w₀ ε K η) η μ g := by
  classical
  let P (s : ℝ) := Tendsto (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)
  let E := {s ∈ Ioo (0:ℝ) 1 | ¬P s}
  have hE : volume E = 0 := by
    have hg' : ∀ᵐ s ∂volume, s ∈ Ioo (0:ℝ) 1 → P s := (ae_restrict_iff' measurableSet_Ioo).mp good
    simpa only [ae_iff,not_imp] using hg'
  obtain ⟨N,first,hfirst,prepared⟩ := exists_regular_prefix A hs p w₀ hε hE (fun _ h ↦ h.1.1)
  obtain ⟨g,hg,ho⟩ := spectralOptimum_exists hs
  obtain ⟨K,η,hK,hη,small,divg,rate⟩ := regular_tail A hs p I hε hμ hM hm hg ho hn hi hE
    (fun s hs out ↦ Classical.byContradiction (fun bad ↦ out ⟨hs,bad⟩)) _ prepared
  refine ⟨g,hg,ho,prepend N (fun _ ↦ 0) K,prepend N first η,tendsto_prepend N _ K hK,?_,
    tendsto_prepend N first η small,recovery_prepend p A w₀ ε N (fun _ ↦ 0) K first η hfirst divg rate⟩
  intro t; unfold prepend; split <;> first | exact hfirst _ | exact hη _

end MuonMargin
