module

public import MuonMargin.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin

private theorem frob_sq {m n : ℕ} (w : FMatrix m n) :
    ‖w‖^2 = ∑ i, ∑ j, (w i j)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

private theorem operator_apply {m n : ℕ} (w : FMatrix m n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (asOperator m n w v) i=inner ℝ (w i) v := by
  change (((Matrix.toLpLin 2 2) (rowMatrix w)) v).ofLp i = _
  rw [Matrix.toLpLin_apply]
  simp [rowMatrix,Matrix.mulVec,dotProduct,PiLp.inner_apply,mul_comm]

theorem operator_frobenius {m n : ℕ} (w : FMatrix m n) :
    opNorm w ≤ ‖w‖ ∧ ‖w‖ ≤ Real.sqrt n*opNorm w := by
  have hopos : 0 ≤ opNorm w := norm_nonneg _
  constructor
  · apply (asOperator m n w).opNorm_le_bound (norm_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg w) (norm_nonneg v))).mp
    rw [EuclideanSpace.norm_sq_eq,mul_pow]
    have hf : ‖w‖^2=∑ i, ‖w i‖^2 := by
      rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]; simp
    rw [hf,Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    rw [operator_apply,Real.norm_eq_abs,sq_abs,← mul_pow]
    have h := abs_real_inner_le_norm (w i) v
    nlinarith only [mul_self_le_mul_self (abs_nonneg _) h,sq_abs (inner ℝ (w i) v)]
  · have hcol (j : Fin n) : ∑ i, (w i j)^2 ≤ (opNorm w)^2 := by
      let v := EuclideanSpace.single j (1:ℝ)
      have hv : ‖v‖=1 := by simp [v,EuclideanSpace.single]
      have hh := (asOperator m n w).le_opNorm v
      rw [hv,mul_one] at hh
      have hs := (sq_le_sq₀ (norm_nonneg _) hopos).mpr hh
      rw [EuclideanSpace.norm_sq_eq] at hs
      have ident (i : Fin m) : (asOperator m n w v) i=w i j := by
        change (((Matrix.toLpLin 2 2) (rowMatrix w)) v).ofLp i = _
        rw [Matrix.toLpLin_apply]
        change ((rowMatrix w).mulVec (Pi.single j 1)) i=_
        rw [Matrix.mulVec_single_one]; rfl
      simpa only [ident,Real.norm_eq_abs,sq_abs] using hs
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hopos)).mp
    rw [frob_sq,Finset.sum_comm,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hcol j)


/-- Either side length can be used, so the sharp bound depends on the smaller dimension. -/
theorem frobenius_le_min_dim {m n : ℕ} (w : FMatrix m n) :
    ‖w‖ ≤ Real.sqrt (min m n)*opNorm w := by
  rcases le_total n m with h | h
  · rw [min_eq_right (by exact_mod_cast h : (n:ℝ) ≤ m)]; exact (operator_frobenius w).2
  rw [min_eq_left (by exact_mod_cast h : (m:ℝ) ≤ n)]
  have hop : 0 ≤ opNorm w := norm_nonneg _
  have hrow (i : Fin m) : ‖w i‖ ≤ opNorm w := by
    by_cases hz : w i=0
    · simpa [hz] using hop
    have hu := (asOperator m n w).unit_le_opNorm (x:=normalized (w i)) (norm_normalized hz).le
    have he := PiLp.norm_apply_le ((asOperator m n w) (normalized (w i))) i
    rw [operator_apply,inner_normalized,real_inner_self_eq_norm_sq,Real.norm_eq_abs,
      show ‖w i‖^2/‖w i‖=‖w i‖ by field_simp,abs_of_nonneg (norm_nonneg _)] at he
    exact he.trans hu
  have hf : ‖w‖^2=∑ i, ‖w i‖^2 := by rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]; simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hop)).1
  rw [hf,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (sq_le_sq₀ (norm_nonneg _) hop).2 (hrow i))

/-- A Frobenius reflection bounds the product of the support pairing and the operator norm. -/
theorem reflection_bound {m r : ℕ} {u : FMatrix m r} (hu : ‖u‖=1) (w : FMatrix m r) :
    2*|inner ℝ u w| * opNorm u ≤ (1+Real.sqrt (min m r))*opNorm w := by
  let c := inner ℝ u w
  have hr : ‖(2*c) • u-w‖=‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs,real_inner_smul_left]
    dsimp [c]; ring
  have htri := norm_add_le (asOperator m r ((2*c) • u-w)) (asOperator m r w)
  rw [← map_add,sub_add_cancel,map_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at htri
  have h₁ := (operator_frobenius ((2*c) • u-w)).1
  have h₂ := frobenius_le_min_dim w
  rw [hr] at h₁
  change 2*|c| * opNorm u ≤ opNorm ((2*c) • u-w)+opNorm w at htri
  change 2*|c| * opNorm u ≤ _
  linarith

private theorem support_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {A : Fin (n+1) → E} {u : E} {g : ℝ} (h : MaxMargin A u g) (v : E)
    (hm : 0 ≤ minScore A v) : minScore A v ≤ g*inner ℝ u v := by
  let m := minScore A v
  let c := inner ℝ u v
  by_contra! hh
  change g*c < m at hh
  have hpos : 0 < 2*g*(m-g*c) := mul_pos (mul_pos (by norm_num) h.1) (sub_pos.mpr hh)
  let T := (g^2*‖v‖^2+1)/(2*g*(m-g*c))
  have hT : 0 ≤ T := div_nonneg (by positivity) hpos.le
  have hid : T*(2*g*(m-g*c))=g^2*‖v‖^2+1 := div_mul_cancel₀ _ hpos.ne'
  obtain ⟨i,hi⟩ := h.2.2.2 (T • u+v)
  rw [inner_add_right,real_inner_smul_right] at hi
  have lo : m ≤ inner ℝ (A i) v := Finset.inf'_le _ (Finset.mem_univ i)
  have hu := mul_le_mul_of_nonneg_left (h.2.2.1 i) hT
  have hineq : T*g+m ≤ g*‖T • u+v‖ := by linarith
  have hsq := (sq_le_sq₀ (add_nonneg (mul_nonneg hT h.1.le) hm) (mul_nonneg h.1.le (norm_nonneg _))).2 hineq
  rw [mul_pow,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hT,h.2.1] at hsq
  change T*(2*g*(m-g*inner ℝ u v))=_ at hid
  nlinarith only [hsq,hid,sq_nonneg m]

/-- For smaller matrix dimension d the selected Frobenius direction attains at least 2/(1+√d)
of every operator-unit competitor's margin. -/
theorem dimension_ratio {m r n : ℕ} {A : Fin (n+1) → FMatrix m r} {u : FMatrix m r} {g : ℝ}
    (h : MaxMargin A u g) (w : FMatrix m r) (hw : opNorm w ≤ 1) :
    (2/(1+Real.sqrt (min m r)))*minScore A w ≤ g/opNorm u := by
  have hune : u ≠ 0 := fun hh => by simpa [hh] using h.2.1
  have hp := opNorm_pos hune
  have hd : 0 < 1+Real.sqrt (min m r) := by positivity
  by_cases hn : 0 ≤ minScore A w
  · have hs := support_margin h w hn
    have hr := reflection_bound h.2.1 w
    have hb := mul_le_mul_of_nonneg_left hw hd.le
    have hraw : 2*minScore A w*opNorm u ≤ g*(1+Real.sqrt (min m r)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hs hp.le,
        mul_le_mul_of_nonneg_left (le_abs_self (inner ℝ u w)) (mul_nonneg h.1.le hp.le),
        mul_le_mul_of_nonneg_left hr h.1.le,mul_le_mul_of_nonneg_left hb h.1.le]
    apply (le_div_iff₀ hp).2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hn)).trans
      (div_nonneg h.1.le hp.le)

private theorem unit_margin_value {m n r : ℕ} {A : Fin (n+1) → FMatrix m r} {u : FMatrix m r}
    {g : ℝ} (h : MaxMargin A u g) : spectralScore A u=g/opNorm u := by
  obtain ⟨i,hi⟩ := h.2.2.2 u
  rw [h.2.1,mul_one] at hi
  have hl : g ≤ minScore A u := Finset.le_inf' _ _ (fun i _ => h.2.2.1 i)
  have hh : minScore A u ≤ g := (Finset.inf'_le _ (Finset.mem_univ i)).trans hi
  rw [spectralScore,le_antisymm hh hl]

/-- First take late iterates at fixed scale, then let the scale grow. -/
theorem spectral_dilation {m r n : ℕ} {A : Fin (n+1) → FMatrix m (r+1)} {u : FMatrix m (r+1)}
    {g : ℝ} (h : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |spectralScore A (run (matrixComponents m (r+1)) A w₀ α ε K η t)-g/opNorm u| < b := by
  obtain ⟨C,hC,hh⟩ := frobenius_dilation (matrixComponents m (r+1)) h w₀ he hD hv hη hz hin hg
  have hune : u ≠ 0 := fun e => by simpa [e] using h.2.1
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.1 (score_continuousAt A hune) b hb
  filter_upwards [hh,eventually_ge_atTop (C/δ+1)] with α hα hα'
  have hap : 0 < α := by linarith [div_pos hC hδ]
  have hscale : C/α < δ := (div_lt_iff₀ hap).2 (by
    have hq := (div_lt_iff₀ hδ).1 (show C/δ < α by linarith); linarith)
  filter_upwards [hα.2] with t ht
  let w := run (matrixComponents m (r+1)) A w₀ α ε K η t
  have hpoint : dist (normalized w) u < δ := by rw [dist_eq_norm]; exact ht.trans_lt hscale
  have ht' := hnear hpoint
  have heq : spectralScore A (normalized w)=spectralScore A w := by
    by_cases hzero : w=0
    · simp [hzero,normalized]
    · exact score_normalized A hzero
  rw [Real.dist_eq,heq,unit_margin_value h] at ht'
  exact ht'

end MuonMargin
