module

public import MuonMargin.Results
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin

theorem opNorm_pos {m r : ℕ} {w : FMatrix m r} (hw : w ≠ 0) : 0 < opNorm w := by
  apply norm_pos_iff.mpr
  intro h
  have hM : rowMatrix w = 0 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.toContinuousLinearMap.injective
    simp only [map_zero]
    exact h
  apply hw
  apply PiLp.ext; intro i; apply PiLp.ext; intro j
  exact congrArg (fun M : Matrix (Fin m) (Fin r) ℝ => M i j) hM

theorem minScore_attained {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (A : Fin (n+1) → E) (w : E) : ∃ i, minScore A w = inner ℝ (A i) w := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => inner ℝ (A i) w)
  exact ⟨i,hi⟩

theorem score_normalized {m n r : ℕ} (A : Fin (n+1) → FMatrix m r) {w : FMatrix m r}
    (hw : w ≠ 0) : spectralScore A (normalized w)=spectralScore A w := by
  have hpos := norm_pos_iff.mpr hw
  have hN : opNorm (normalized w)=‖w‖⁻¹*opNorm w := by
    unfold opNorm normalized
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hm : minScore A (normalized w)=minScore A w/‖w‖ := by
    obtain ⟨i,hi⟩ := minScore_attained A w
    obtain ⟨j,hj⟩ := minScore_attained A (normalized w)
    apply le_antisymm
    · rw [hi]
      have hh := Finset.inf'_le (fun j => inner ℝ (A j) (normalized w)) (Finset.mem_univ i)
      simpa only [minScore,inner_normalized] using hh
    · rw [hj,inner_normalized]
      exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) hpos.le
  unfold spectralScore
  rw [hN,hm]
  field_simp

theorem score_continuousAt {m n r : ℕ} (A : Fin (n+1) → FMatrix m r) {u : FMatrix m r}
    (hu : u ≠ 0) : ContinuousAt (spectralScore A) u := by
  have hm : Continuous (minScore A) := Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => by fun_prop)
  have ho : Continuous (opNorm (m:=m) (n:=r)) :=
    (asOperator m r).continuous_of_finiteDimensional.norm
  exact hm.continuousAt.div ho.continuousAt (opNorm_pos hu).ne'

/-- At a fixed scale the slow-rise regime selects the stated operator-norm margin. -/
theorem slow_spectral_margin {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    {u : FMatrix m (r+1)} {g : ℝ} (hm : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    let w := run (matrixComponents m (r+1)) A w₀ α ε K η
    Tendsto (fun t => spectralScore A (w t)) atTop (𝓝 (g/opNorm u)) := by
  let w := run (matrixComponents m (r+1)) A w₀ α ε K η
  have hlim := (frobenius_slow (matrixComponents m (r+1)) hm w₀ hα he hD hη hz hin hg).2
  change Tendsto (fun t => normalized (w t)) atTop (𝓝 u) at hlim
  have hune : u ≠ 0 := fun h => by simpa [h] using hm.2.1
  have hne : ∀ᶠ t in atTop, normalized (w t) ≠ 0 := hlim.eventually_ne hune
  have eq_score : spectralScore A u=g/opNorm u := by
    obtain ⟨j,hj⟩ := hm.2.2.2 u
    rw [hm.2.1,mul_one] at hj
    have hlow : g ≤ minScore A u := Finset.le_inf' _ _ (fun i _ => hm.2.2.1 i)
    have hup : minScore A u ≤ g := (Finset.inf'_le _ (Finset.mem_univ j)).trans hj
    rw [spectralScore,le_antisymm hup hlow]
  have hh := (score_continuousAt A hune).tendsto.comp hlim
  rw [eq_score] at hh
  refine hh.congr' ?_
  filter_upwards [hne] with t ht
  apply score_normalized
  intro h
  exact ht (by simp [h,normalized])

/-- Each matrix entry is bounded by the Euclidean operator norm. -/
theorem entry_le_opNorm {m n : ℕ} (w : FMatrix m n) (i : Fin m) (j : Fin n) :
    |w i j| ≤ opNorm w := by
  let v := EuclideanSpace.single j (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v,EuclideanSpace.single]
  have hh := (asOperator m n w).le_opNorm v
  rw [hv,mul_one] at hh
  have hc := PiLp.norm_apply_le ((asOperator m n w) v) i
  have hid : ((asOperator m n w) v) i=w i j := by
    change (((Matrix.toLpLin 2 2) (rowMatrix w)) v).ofLp i = _
    rw [Matrix.toLpLin_apply]
    change ((rowMatrix w).mulVec (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one]; rfl
  rw [hid,Real.norm_eq_abs] at hc
  exact hc.trans hh

private theorem diag_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (asOperator 2 2 (diagonalMatrix a b) v) i = (if i=0 then a else b)*v i := by
  change (((Matrix.toLpLin 2 2) (rowMatrix (diagonalMatrix a b))) v).ofLp i = _
  rw [Matrix.toLpLin_apply]
  fin_cases i <;> simp [rowMatrix,diagonalMatrix,Matrix.mulVec,dotProduct]

theorem diagonal_opNorm (a b : ℝ) : opNorm (diagonalMatrix a b)=max |a| |b| := by
  let M := max |a| |b|
  have ha : |a| ≤ M := le_max_left _ _
  have hb : |b| ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  apply le_antisymm
  · apply (asOperator 2 2 (diagonalMatrix a b)).opNorm_le_bound hM
    intro v
    have hs₁ := mul_self_le_mul_self (abs_nonneg a) ha
    have hs₂ := mul_self_le_mul_self (abs_nonneg b) hb
    have hq : ‖(asOperator 2 2) (diagonalMatrix a b) v‖^2 ≤ (M*‖v‖)^2 := by
      rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two,diag_apply,Fin.isValue,one_ne_zero,ite_true,ite_false,Real.norm_eq_abs,sq_abs]
      rw [← sq, sq_abs] at hs₁ hs₂
      nlinarith only [mul_le_mul_of_nonneg_right hs₁ (sq_nonneg (v 0)),
        mul_le_mul_of_nonneg_right hs₂ (sq_nonneg (v 1))]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hq
  · apply max_le
    · simpa [diagonalMatrix] using entry_le_opNorm (diagonalMatrix a b) 0 0
    · simpa [diagonalMatrix] using entry_le_opNorm (diagonalMatrix a b) 1 1

theorem diagonal_score_formula (a b : ℝ) (w : FMatrix 2 2) :
    inner ℝ (diagonalMatrix a b) w=a*w 0 0+b*w 1 1 := by
  simp [PiLp.inner_apply,diagonalMatrix,Fin.sum_univ_two]
  ring

/-- The identity attains score three, and no unit operator-norm matrix has a larger
score for the signed datum diag(2,1). -/
theorem diagonal_optimum :
    (∀ w : FMatrix 2 2, opNorm w ≤ 1 → inner ℝ (diagonalMatrix 2 1) w ≤ 3) ∧
    opNorm (diagonalMatrix 1 1)=1 ∧ inner ℝ (diagonalMatrix 2 1) (diagonalMatrix 1 1)=3 := by
  refine ⟨fun w hw => ?_,by norm_num [diagonal_opNorm],by rw [diagonal_score_formula]; norm_num [diagonalMatrix]⟩
  rw [diagonal_score_formula]
  have h₁ := (le_abs_self (w 0 0)).trans ((entry_le_opNorm w 0 0).trans hw)
  have h₂ := (le_abs_self (w 1 1)).trans ((entry_le_opNorm w 1 1).trans hw)
  linarith

theorem diagonal_fraction (w : Diagonal) :
    inner ℝ (diagonalMatrix 2 1) (diagonalMatrix w.1 w.2) /
      (3*opNorm (diagonalMatrix w.1 w.2)) = marginFraction w := by
  rw [diagonal_score_formula,diagonal_opNorm]
  simp [diagonalMatrix,marginFraction]

end MuonMargin
