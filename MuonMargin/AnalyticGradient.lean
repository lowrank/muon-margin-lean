module

public import MuonMargin.Preparation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Regular normalized gradients of the exponential loss -/

public section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace MuonMargin

variable {m r n : ℕ}

@[expose] noncomputable def gradientScale (A : Fin (n+1) → FMatrix m r) (ε : ℝ) (w : FMatrix m r) : ℝ :=
  loss A 1 w / (ε + loss A 1 w * ‖meanData A 1 w‖)

@[expose] def RegularGradient (A : Fin (n+1) → FMatrix m r) (ε : ℝ) (E : Set ℝ) (w : FMatrix m r) : Prop :=
  ∀ s ∈ E, gramTest (gradientScale A ε w • rowMatrix (meanData A 1 w)) s ≠ 0

theorem gradientScale_pos (A : Fin (n+1) → FMatrix m r) {ε : ℝ} (hε : 0 < ε)
    (w : FMatrix m r) : 0 < gradientScale A ε w :=
  div_pos (loss_pos ..) (add_pos_of_pos_of_nonneg hε (mul_nonneg (loss_pos ..).le (norm_nonneg _)))

theorem regular_input {A : Fin (n+1) → FMatrix m r} {ε : ℝ} {E : Set ℝ} {w : FMatrix m r}
    (hw : RegularGradient A ε E w) (j : Fin r) :
    gradientScale A ε w * ‖rightPart (meanData A 1 w) j‖ ∉ E := fun hj ↦
  hw _ hj (gramTest_singular _ _ j)

private theorem analytic_mass_term (A : Fin (n+1) → FMatrix m r) (i : Fin (n+1))
    {w : ℝ → FMatrix m r} {t : ℝ} (hw : AnalyticAt ℝ w t) :
    AnalyticAt ℝ (fun u ↦ Real.exp (-1 * inner ℝ (A i) (w u))) t :=
  (analyticAt_const.mul (((innerSL ℝ (A i)).analyticAt _).comp hw)).rexp

theorem analytic_meanData (A : Fin (n+1) → FMatrix m r)
    {w : ℝ → FMatrix m r} {t : ℝ} (hw : AnalyticAt ℝ w t) :
    AnalyticAt ℝ (fun u ↦ meanData A 1 (w u)) t := by
  have mass := Finset.analyticAt_fun_sum Finset.univ (fun i _ ↦ analytic_mass_term A i hw)
  apply Finset.analyticAt_fun_sum
  exact fun i _ ↦ ((analytic_mass_term A i hw).div mass (mass_pos A 1 (w t)).ne').smul analyticAt_const

theorem analytic_loss (A : Fin (n+1) → FMatrix m r) {w : ℝ → FMatrix m r}
    {t : ℝ} (hw : AnalyticAt ℝ w t) : AnalyticAt ℝ (fun u ↦ loss A 1 (w u)) t :=
  (Finset.analyticAt_fun_sum Finset.univ (fun i _ ↦ analytic_mass_term A i hw)).div
    analyticAt_const (by positivity : ((n+1 : ℕ) : ℝ) ≠ 0)

theorem analytic_gradientScale (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ → FMatrix m r} {t : ℝ} (hw : AnalyticAt ℝ w t) :
    AnalyticAt ℝ (fun u ↦ gradientScale A ε (w u)) t := by
  obtain ⟨v,g,hg⟩ := maxMargin_exists hs
  let z (u : ℝ) := meanData A 1 (w u)
  have hz : AnalyticAt ℝ z t := analytic_meanData A hw
  have hp : 0 < ‖z t‖ := hg.1.trans_le (mean_lower hg 1 (w t))
  have normA : AnalyticAt ℝ (fun u ↦ ‖z u‖) t :=
    (hz.contDiffAt.norm ℝ (norm_pos_iff.mp hp) : ContDiffAt ℝ ω _ t).analyticAt
  exact (analytic_loss A hw).div (analyticAt_const.add ((analytic_loss A hw).mul normA))
    (add_pos_of_pos_of_nonneg hε (mul_nonneg (loss_pos ..).le (norm_nonneg _))).ne'

theorem analytic_gradient_entry (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ → FMatrix m r} {t : ℝ} (hw : AnalyticAt ℝ w t) (i : Fin m) (j : Fin r) :
    AnalyticAt ℝ (fun u ↦ gradientScale A ε (w u) * rowMatrix (meanData A 1 (w u)) i j) t := by
  apply (analytic_gradientScale A hs hε hw).mul
  exact ((EuclideanSpace.proj j (𝕜 := ℝ)).analyticAt _).comp
    (((PiLp.proj _ _ i : FMatrix m r →L[ℝ] EuclideanSpace ℝ (Fin r)).analyticAt _).comp
       (analytic_meanData A hw))

/-- A line through a regular gradient hits singular values from a prescribed null
set only at a null set of outer step sizes. The update direction may be arbitrary. -/
theorem regular_line_ae (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε) {E : Set ℝ}
    (null : volume E = 0) (w d : FMatrix m r) (start : RegularGradient A ε E w) :
    ∀ᵐ (t : ℝ) ∂volume, RegularGradient A ε E (w + t • d) := by
  let B (t : ℝ) := gradientScale A ε (w+t • d) • rowMatrix (meanData A 1 (w+t • d))
  have ha i j t : AnalyticAt ℝ (fun u ↦ B u i j) t :=
    analytic_gradient_entry A hs hε (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) i j
  have hz := analytic_null_levels (fun x : ℝ × ℝ ↦ gramTest (B x.1) x.2)
    (gramTest_analyticAt ha) null (fun s h ↦ ⟨0, by simpa [B] using start s h⟩)
  rw [ae_iff]
  simpa only [RegularGradient, not_forall, not_not, exists_prop] using hz

theorem exists_regular_step (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) {ε : ℝ} (hε : 0 < ε) {E : Set ℝ}
    (null : volume E = 0) (w d : FMatrix m r) (start : RegularGradient A ε E w) {a b : ℝ}
    (hab : a < b) : ∃ t ∈ Ioo a b, RegularGradient A ε E (w + t • d) := by
  have vf : 0 < volume (Ioo a b) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (frequently_ae_mem_iff.mpr vf.ne').and_eventually
    (regular_line_ae A hs hε null w d start) |>.exists

end MuonMargin
