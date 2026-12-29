module

public import MuonMargin.WidthRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter
open scoped Topology
namespace MuonMargin

private theorem axis_inner (q : ℕ) (a : ℝ) (w : FMatrix (q+1) (q+1)) :
    inner ℝ (axisMatrix q a) w=a*w 0 0+∑ j : Fin q, w j.succ j.succ := by
  have rows (i : Fin (q+1)) : inner ℝ (axisMatrix q a i) (w i) =
      (if i=0 then a else 1)*w i i := by
    simp [PiLp.inner_apply,axisMatrix,ite_mul,Finset.sum_ite_eq,mul_comm]
  rw [PiLp.inner_apply]
  simp_rw [rows]
  rw [Fin.sum_univ_succ]
  simp

private theorem axis_opNorm (q : ℕ) {a : ℝ} (ha : 1 ≤ a) : opNorm (axisMatrix q a)=a := by
  have hap : 0 ≤ a := by linarith
  apply le_antisymm
  · apply (asOperator _ _ _).opNorm_le_bound hap
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hap (norm_nonneg x))).mp
    rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    have hid : (asOperator _ _ (axisMatrix q a) x) i = (if i=0 then a else 1)*x i := by
      change (((Matrix.toLpLin 2 2) (rowMatrix (axisMatrix q a))) x).ofLp i=_
      rw [Matrix.toLpLin_apply]
      simp [rowMatrix,axisMatrix,Matrix.mulVec,dotProduct,ite_mul,Finset.sum_ite_eq]
    rw [hid,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    split_ifs <;> nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) ha]
  · have hh := entry_le_opNorm (axisMatrix q a) 0 0
    simpa [axisMatrix,abs_of_nonneg hap] using hh

/-- The identity maximizes the score on the operator-norm ball for the extremal data. -/
theorem axis_optimum (q : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∀ w : FMatrix (q+1) (q+1), opNorm w ≤ 1 → inner ℝ (axisMatrix q a) w ≤ a+q) ∧
    opNorm (axisMatrix q 1)=1 ∧ inner ℝ (axisMatrix q a) (axisMatrix q 1)=a+q := by
  refine ⟨fun w hw => ?_,axis_opNorm q le_rfl,?_⟩
  · have hcoord (i : Fin (q+1)) := (le_abs_self (w i i)).trans ((entry_le_opNorm w i i).trans hw)
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i : Fin q => fun _ => hcoord i.succ)
    simp at hsum
    rw [axis_inner]
    linarith [mul_le_mul_of_nonneg_left (hcoord 0) (show 0≤a by linarith)]
  · rw [axis_inner]; simp [axisMatrix]

private theorem singleton_margin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (hx : x ≠ 0) : MaxMargin (fun _ : Fin 1 => x) (normalized x) ‖x‖ := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨hn,norm_normalized hx,fun _ => ?_,fun w => ⟨0,real_inner_le_norm _ _⟩⟩
  rw [inner_normalized,real_inner_self_eq_norm_sq]
  exact le_of_eq (by field_simp)

private theorem axis_value (q : ℕ) :
    let a := 1+Real.sqrt (q+1:ℕ)
    let x := axisMatrix q a
    ‖x‖ / opNorm (normalized x) / (a+q) = 2/(1+Real.sqrt (q+1:ℕ)) := by
  let s := Real.sqrt (q+1:ℕ)
  let a := 1+s
  let x := axisMatrix q a
  change ‖x‖ / opNorm (normalized x)/(a+q) = 2/(1+s)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hap : 0 < a := by linarith
  have hsquare : s^2=(q:ℝ)+1 := by simpa [s] using Real.sq_sqrt (show (0:ℝ)≤(q+1:ℕ) by positivity)
  have hxo : opNorm x=a := axis_opNorm q ha
  have hxn : 0 < ‖x‖ := hap.trans_le (hxo ▸ (operator_frobenius x).1)
  have hnorm : ‖x‖^2 = a^2+q := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (axisMatrix q a) x=_
    rw [axis_inner]; simp [x,axisMatrix,sq]
  have hop : opNorm (normalized x)=‖x‖⁻¹*a := by
    unfold opNorm normalized
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxn.le)]
    change ‖x‖⁻¹*opNorm x=_; rw [hxo]
  rw [hop]
  have id : a^2+(q:ℝ)=2*(a+q) := by dsimp [a]; nlinarith only [hsquare]
  change _ = 2/a
  field_simp [hxn.ne',hap.ne',show a+(q:ℝ) ≠ 0 by positivity]
  nlinarith only [hnorm,id,congrArg (fun z : ℝ => z*a) (hnorm.trans id)]

/-- In every square dimension a single strictly separable example attains the universal
dimension factor in the successive large-time, large-scale limit. -/
theorem extremal_margin_fraction (q : ℕ) {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    let a := 1+Real.sqrt (q+1:ℕ)
    let A := fun _ : Fin 1 => axisMatrix q a
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
      |spectralScore A w/(a+q)-2/(1+Real.sqrt (q+1:ℕ))| < b := by
  let s := Real.sqrt (q+1:ℕ)
  let a := 1+s
  let x := axisMatrix q a
  let A := fun _ : Fin 1 => x
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hap : 0 < a := by linarith
  have hp : 0 < a+(q:ℝ) := by positivity
  have hx : x ≠ 0 := by
    intro h
    have hh : x 0 0 = 0 := congrArg (fun w : FMatrix (q+1) (q+1) => w 0 0) h
    change (if (0:Fin (q+1))=0 then (if (0:Fin (q+1))=0 then a else 1) else 0)=0 at hh
    simp at hh; linarith
  have hmain := spectral_dilation (singleton_margin x hx) 0 he hD hv hη hz hin hg (mul_pos hb hp)
  filter_upwards [hmain] with α hα
  filter_upwards [hα] with t ht
  let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
  change |spectralScore A w/(a+q)-2/(1+s)| < b
  have id : ‖x‖/opNorm (normalized x)/(a+q)=2/(1+s) := axis_value q
  rw [← id,← sub_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact ht

/-- Any proposed positive spectral-margin fraction fails in a finite square dimension.
The sample has one example and the matrix algorithm starts at zero. -/
theorem arbitrarily_small_fraction {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∃ q : ℕ, ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let a := 1+Real.sqrt (q+1:ℕ)
      let A := fun _ : Fin 1 => axisMatrix q a
      let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
      spectralScore A w/(a+q) < b := by
  obtain ⟨q,hq⟩ := exists_nat_ge ((4/b)^2)
  let s := Real.sqrt (q+1:ℕ)
  have hsp : 0 ≤ s := Real.sqrt_nonneg _
  have hh : (4/b)^2 ≤ s^2 := by
    rw [show s^2=((q+1:ℕ):ℝ) from Real.sq_sqrt (by positivity)]
    push_cast; linarith
  have hs := (sq_le_sq₀ (show 0 ≤ 4/b by positivity) hsp).1 hh
  have hsmall : 2/(1+s) ≤ b/2 := (div_le_iff₀ (by positivity)).2 (by
    linarith only [(div_le_iff₀ hb).1 hs,hb])
  refine ⟨q,?_⟩
  filter_upwards [extremal_margin_fraction q he hD hv hη hz hin hg (show 0<b/2 by linarith)] with α hα
  filter_upwards [hα] with t ht
  have hdev := (abs_lt.1 ht).2
  dsimp only at hdev ⊢
  change 2/(1+Real.sqrt (q+1:ℕ)) ≤ b/2 at hsmall
  linarith only [hdev,hsmall]

end MuonMargin
