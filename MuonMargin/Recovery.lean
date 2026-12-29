module

public import MuonMargin.PolynomialTraining
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the spectral margin from summable singular-value deficits -/

@[expose] public section
open Filter
open scoped BigOperators Topology
namespace MuonMargin

/-- Maximum nuclear norm of a signed example. The column index includes zero singular values. -/
noncomputable def nuclearRadius {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ‖rightPart (A i) j‖)

/-- The two rates in the paper, with a single finite constant and the stated order of time. -/
def RecoveryRate {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (w : ℕ → FMatrix m r)
    (η : ℕ → ℝ) (μ g : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ t in atTop,
    |(-Real.log (loss A 1 (w t))) - μ*g*elapsed η t| ≤ C ∧
    0 ≤ g - spectralScore A (w t) ∧ g - spectralScore A (w t) ≤ C / elapsed η t

theorem spectralOptimum_exists {m r n : ℕ} {A : Fin (n+1) → FMatrix m r}
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) : ∃ g > (0 : ℝ), SpectralOptimum A g := by
  classical
  let ball := {w : FMatrix m r | opNorm w ≤ 1}
  have hc : Continuous (fun w : FMatrix m r ↦ opNorm w) :=
    (asOperator m r).continuous_of_finiteDimensional.norm
  have compact : IsCompact ball := by
    apply (isCompact_closedBall (0 : FMatrix m r) (Real.sqrt r)).of_isClosed_subset
      (isClosed_le hc continuous_const)
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (operator_frobenius w).2.trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hw)
  have cont : Continuous (minScore A) := Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ ↦ by fun_prop)
  have zero_mem : (0 : FMatrix m r) ∈ ball := by simp [ball, opNorm]
  obtain ⟨u, hu, hmax⟩ := compact.exists_isMaxOn ⟨0,zero_mem⟩ cont.continuousOn
  have scale {v : FMatrix m r} (hv : v ≠ 0) :
      (opNorm v)⁻¹ • v ∈ ball := by
    change ‖asOperator m r ((opNorm v)⁻¹ • v)‖ ≤ 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (opNorm_pos hv))]
    change (opNorm v)⁻¹ * opNorm v ≤ 1
    rw [inv_mul_cancel₀ (opNorm_pos hv).ne']
  obtain ⟨v,hv⟩ := hs
  have hv₀ : v ≠ 0 := by rintro rfl; simpa using hv 0
  have pos : 0 < minScore A u := by
    apply lt_of_lt_of_le _ (hmax (scale hv₀))
    obtain ⟨i,hi⟩ := minScore_attained A ((opNorm v)⁻¹ • v)
    rw [hi, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (opNorm_pos hv₀)) (hv i)
  refine ⟨minScore A u, pos, ⟨u,hu,fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩, ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw, minScore, opNorm]
  obtain ⟨i,hi⟩ := minScore_attained A ((opNorm w)⁻¹ • w)
  have h : minScore A ((opNorm w)⁻¹ • w) ≤ minScore A u := hmax (scale hw)
  rw [hi, real_inner_smul_right, inv_mul_eq_div] at h
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans ((div_le_iff₀ (opNorm_pos hw)).mp h)

private theorem score_loss {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (w : FMatrix m r) :
    -Real.log (loss A 1 w) ≤ minScore A w + Real.log (n+1 : ℕ) := by
  obtain ⟨i,hi⟩ := minScore_attained A w
  have h := individual_score (α := 1) (A := A) w i
  rw [hi]; linarith

/-- Loss and parameter norm bounds imply both rates, also for a nonunit scalar orbit mean. -/
theorem recovery_of_log_norm {m r n : ℕ} {A : Fin (n+1) → FMatrix m r} {w : ℕ → FMatrix m r}
    {η : ℕ → ℝ} {g μ B D : ℝ} (hg : 0 < g) (hμ : 0 < μ) (ho : SpectralOptimum A g)
    (hin : Tendsto (elapsed η) atTop atTop)
    (h : ∀ᶠ t in atTop, μ*g*elapsed η t-B ≤ -Real.log (loss A 1 (w t)) ∧
      opNorm (w t) ≤ μ*elapsed η t+D) : RecoveryRate A w η μ g := by
  let l := Real.log (n+1 : ℕ)
  let e := |B| + |l| + g*|D| + 1
  have hB := le_abs_self B
  have hl := le_abs_self l
  have hD := mul_le_mul_of_nonneg_left (le_abs_self D) hg.le
  have he : 0 < e := by dsimp [e]; positivity
  have he' : B+l ≤ e := by dsimp [e]; linarith [mul_nonneg hg.le (abs_nonneg D)]
  refine ⟨e + 2*e/μ, by positivity, ?_⟩
  filter_upwards [h, hin.eventually_ge_atTop ((2*e)/(μ*g)+1)] with t ht hS
  let S := elapsed η t
  let mₜ := minScore A (w t)
  let N := opNorm (w t)
  let z := -Real.log (loss A 1 (w t))
  change μ*g*S-B ≤ z ∧ N ≤ μ*S+D at ht
  have h₁ : z ≤ mₜ+l := score_loss A (w t)
  have h₂ : mₜ ≤ g*N := ho.2 _
  have h₃ : μ*g*S/2 ≥ e := by
    have hh : 2*e/(μ*g) ≤ S := by linarith
    have := (div_le_iff₀ (mul_pos hμ hg)).mp hh
    linarith
  have hS₀ : 0 < S := lt_of_lt_of_le (by positivity : 0 < 2*e/(μ*g)+1) hS
  have hN : μ*S/2 ≤ N := by nlinarith only [h₃,h₁,h₂,he',ht.1,hg]
  have hN₀ : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hdiff : g*N-mₜ ≤ e := by
    have hd := mul_le_mul_of_nonneg_left ht.2 hg.le
    dsimp [e]; linarith
  have zup : z - μ*g*S ≤ e := by
    have hd := mul_le_mul_of_nonneg_left ht.2 hg.le
    dsimp [e]; linarith [abs_nonneg B]
  change |z-μ*g*S| ≤ _ ∧ 0 ≤ g-mₜ/N ∧ g-mₜ/N ≤ _/S
  refine ⟨abs_le.mpr ⟨?_,?_⟩, sub_nonneg.mpr ((div_le_iff₀ hN₀).mpr h₂), ?_⟩
  · dsimp [e] at *; linarith [div_nonneg (show 0 ≤ 2*(|B|+|l|+g*|D|+1) by positivity) hμ.le,
      mul_nonneg hg.le (abs_nonneg D), abs_nonneg l]
  · linarith [div_nonneg (show 0 ≤ 2*e by positivity) hμ.le]
  · rw [sub_div' (ne_of_gt hN₀)]
    calc
      _ ≤ e/N := div_le_div_of_nonneg_right hdiff hN₀.le
      _ ≤ e/(μ*S/2) := div_le_div_of_nonneg_left he.le (by positivity) hN
      _ = (2*e/μ)/S := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hS₀.le

theorem norm_le_nuclearRadius {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (i : Fin (n+1)) :
    ‖A i‖ ≤ nuclearRadius A := calc
  ‖A i‖ = ‖∑ j, rightPart (A i) j‖ := congrArg norm ((matrixComponents m r).reconstruct (A i)).symm
  _ ≤ ∑ j, ‖rightPart (A i) j‖ := norm_sum_le _ _
  _ ≤ nuclearRadius A := Finset.le_sup' (fun x ↦ ∑ j, ‖rightPart (A x) j‖) (Finset.mem_univ i)

private theorem loss_inverse_bound {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (w : FMatrix m r) :
    1 / loss A 1 w ≤ Real.exp (nuclearRadius A * opNorm w) := by
  have h (i : Fin (n+1)) : inner ℝ (A i) w ≤ nuclearRadius A * opNorm w :=
    (support_singular_sum _ _).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun x ↦ ∑ j, ‖rightPart (A x) j‖) (Finset.mem_univ i)) (norm_nonneg _))
  have low : Real.exp (-(nuclearRadius A * opNorm w)) ≤ loss A 1 w := by
    unfold loss
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = ∑ _ : Fin (n+1), Real.exp (-(nuclearRadius A * opNorm w)) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ Real.exp_le_exp.mpr (by linarith [h i]))
  rw [Real.exp_neg] at low
  rw [one_div]
  exact inv_le_of_inv_le₀ (Real.exp_pos _) low

set_option maxHeartbeats 1500000 in
/-- Summability criterion for fixed-point recovery on the actual matrix trajectory. -/
theorem polynomial_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) {ε g q : ℝ} (hε : 0 < ε) (hg : 0 < g) (ho : SpectralOptimum A g)
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (hq : 0 < q)
    (halign : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1, s*(1-p^[k] s) ≤ q^k)
    (K : ℕ → ℕ) (η : ℕ → ℝ) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hsq : Summable (fun t ↦ (η t)^2))
    (hbudget : Summable (fun t ↦ η t * q^(K t) * Real.exp (nuclearRadius A * elapsed η t))) :
    RecoveryRate A (polynomialRun p A w₀ ε K η) η 1 g := by
  let w := polynomialRun p A w₀ ε K η
  let L t := loss A 1 (w t)
  let z t := meanData A 1 (w t)
  let a t := L t / (ε + L t * ‖z t‖)
  let E t := polynomialUpdate p A ε (K t) (w t)
  let R := nuclearRadius A
  have hR : 0 ≤ R := (norm_nonneg (A 0)).trans (norm_le_nuclearRadius A 0)
  have hL (t) : 0 < L t := loss_pos _ _ _
  have ha (t) : 0 < a t := div_pos (hL t) (add_pos_of_pos_of_nonneg hε
    (mul_nonneg (hL t).le (norm_nonneg _)))
  have input (t) (j : Fin r) : a t * ‖rightPart (z t) j‖ ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨mul_nonneg (ha _).le (norm_nonneg _), ?_⟩
    have hb := part_le (matrixComponents m r) (z t) j
    calc
      _ ≤ a t * ‖z t‖ := mul_le_mul_of_nonneg_left hb (ha _).le
      _ ≤ 1 := by
        dsimp only [a]
        rw [div_mul_eq_mul_div, div_le_one (add_pos_of_pos_of_nonneg hε (mul_nonneg (hL t).le (norm_nonneg _)))]
        linarith
  have opE (t) : opNorm (E t) ≤ 1 := by
    change opNorm (spectralMap (fun s ↦ p^[K t] (a t * s)) (z t)) ≤ 1
    apply spectralMap_opNorm
    intro j
    have h := hm.iterate (K t) (input t j)
    exact (abs_of_nonneg h.1).le.trans h.2
  have boundW (t) : opNorm (w t) ≤ opNorm w₀ + elapsed η t := by
    induction t with
    | zero => simp [w, polynomialRun, elapsed]
    | succ t ih =>
      rw [elapsed_succ]
      change ‖asOperator m r (w t + η t • E t)‖ ≤ _
      rw [map_add, map_smul]
      have hh := norm_add_le (asOperator m r (w t)) (η t • asOperator m r (E t))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη t)] at hh
      apply hh.trans
      change opNorm (w t) + η t * opNorm (E t) ≤ _
      linarith [mul_le_of_le_one_right (hη t) (opE t)]
  obtain ⟨v,hv,hscore⟩ := ho.1
  have nuc (t) : g ≤ ∑ j, ‖rightPart (z t) j‖ := by
    have hg' : g ≤ inner ℝ (z t) v := calc
      g = ∑ i, weight A 1 (w t) i*g := by rw [← Finset.sum_mul, sum_weights, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hscore i) (weight_nonneg ..))
      _ = _ := by simp [z, meanData, sum_inner, real_inner_smul_left]
    exact hg'.trans ((support_singular_sum _ _).trans
      (mul_le_of_le_one_right (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) hv))
  have align (t) : g - (r:ℝ) * (q^(K t) / a t) ≤ inner ℝ (z t) (E t) := by
    change _ ≤ inner ℝ (z t) (spectralMap _ _)
    rw [spectralMap_score]
    have hh (j : Fin r) : ‖rightPart (z t) j‖ -
        p^[K t] (a t*‖rightPart (z t) j‖)*‖rightPart (z t) j‖ ≤ q^(K t)/a t := by
      apply (le_div_iff₀ (ha t)).mpr
      nlinarith only [halign (K t) _ (input t j)]
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ hh j)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    linarith [nuc t]
  let C := (r:ℝ) * (R + ε*Real.exp (R*opNorm w₀))
  let B := R * Real.sqrt r
  let err t := C*(η t * q^(K t) * Real.exp (R*elapsed η t)) + B^2*(η t)^2
  have hsErr : Summable err := (hbudget.mul_left C).add (hsq.mul_left (B^2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have herr (t) : 0 ≤ err t := by dsimp [err]; positivity [hη t]
  have inva (t) : (a t)⁻¹ ≤ (R+ε*Real.exp (R*opNorm w₀))*Real.exp (R*elapsed η t) := by
    have h₁ := (loss_inverse_bound A (w t)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (boundW t) hR))
    change 1 / L t ≤ Real.exp (R * (opNorm w₀ + elapsed η t)) at h₁
    rw [mul_add, Real.exp_add] at h₁
    have h₂ : 1 ≤ Real.exp (R * elapsed η t) := Real.one_le_exp
      (mul_nonneg hR (Finset.sum_nonneg (fun i _ ↦ hη i)))
    have hid : (a t)⁻¹ = ‖z t‖ + ε*(1/L t) := by dsimp only [a]; field_simp [(hL t).ne']; ring
    rw [hid]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hε.le, mean_upper (norm_le_nuclearRadius A) 1 (w t),
      mul_le_mul_of_nonneg_left h₂ hR]
  have frob (t) : ‖E t‖ ≤ Real.sqrt r :=
    (operator_frobenius _).2.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (opE t))
  have hB : 0 ≤ B := mul_nonneg hR (Real.sqrt_nonneg _)
  have small : ∀ᶠ t in atTop, η t * B < 1 := by
    have hb : Tendsto (fun t ↦ η t*B) atTop (𝓝 0) := by simpa using hz.mul_const B
    exact hb.eventually_lt_const zero_lt_one
  have step : ∀ᶠ t in atTop, Real.log (L (t+1)) - Real.log (L t) ≤ -g*η t+err t := by
    filter_upwards [small] with t ht
    have he : η t*R*‖E t‖ ≤ η t*B := by
      dsimp only [B]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (frob t) (mul_nonneg (hη t) hR)
    have hh := logloss_step (A:=A) (w t) (E t) (norm_le_nuclearRadius A) zero_le_one (hη t)
      (by simpa using he.trans ht.le)
    simp only [one_mul, neg_mul] at hh
    have hpower := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (hη t) hR) (norm_nonneg _)) he 2
    have lin := mul_le_mul_of_nonneg_left (align t) (hη t)
    have cap := mul_le_mul_of_nonneg_left (inva t)
      (mul_nonneg (mul_nonneg (hη t) (Nat.cast_nonneg r)) (pow_nonneg hq.le (K t)))
    change Real.log (L (t+1))-Real.log (L t) ≤ _ at hh
    dsimp only [err,C]
    simp only [div_eq_mul_inv] at lin
    nlinarith only [hh,lin,cap,hpower]
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 step
  let U t := Real.log (L t) + g * elapsed η t
  have htail : ∀ t, t₀ ≤ t → U t ≤ U t₀ + ∑ i ∈ Finset.range t, err i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => linarith [Finset.sum_nonneg (s := Finset.range t₀) (fun i _ ↦ herr i)]
    | succ t ht ih =>
      have hh := ht₀ t ht
      dsimp only [U] at *
      rw [elapsed_succ, Finset.sum_range_succ]
      linarith
  apply recovery_of_log_norm hg zero_lt_one ho hin
    (B := U t₀ + ∑' i, err i) (D := opNorm w₀)
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hh := htail t ht
  have hs := hsErr.sum_le_tsum (Finset.range t) (fun i _ ↦ herr i)
  simp only [one_mul]
  exact ⟨by dsimp only [U,L,w] at hh ⊢; linarith, by simpa [add_comm] using boundW t⟩

end MuonMargin
