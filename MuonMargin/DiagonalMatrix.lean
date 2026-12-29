module

public import MuonMargin.Spectral
public import MuonMargin.Obstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Filter Matrix
open scoped Topology
namespace MuonMargin

private theorem diag_frob_sq (a b : ℝ) : ‖diagonalMatrix a b‖^2 = a^2+b^2 := by
  rw [← real_inner_self_eq_norm_sq,diagonal_score_formula]
  simp [diagonalMatrix,sq]

private theorem base_gram :
    (rowMatrix (diagonalMatrix 2 1)).conjTranspose * rowMatrix (diagonalMatrix 2 1) =
    Matrix.diagonal (fun i : Fin 2 => if i=0 then (4:ℝ) else 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.diagonal_apply,Fin.sum_univ_two,rowMatrix,diagonalMatrix]

/-- The spectral theorem's choice of signs and eigenvalue order does not change the singular components. -/
private theorem base_parts (j : Fin 2) :
    rightPart (diagonalMatrix 2 1) j=diagonalMatrix 2 0 ∨
    rightPart (diagonalMatrix 2 1) j=diagonalMatrix 0 1 := by
  let z := diagonalMatrix 2 1
  let v := rightBasis z j
  let hG := Matrix.isHermitian_conjTranspose_mul_self (rowMatrix z)
  let l := hG.eigenvalues j
  have hev := hG.mulVec_eigenvectorBasis j
  change ((rowMatrix (diagonalMatrix 2 1)).conjTranspose * rowMatrix (diagonalMatrix 2 1)).mulVec v.ofLp = l • v.ofLp at hev
  rw [base_gram] at hev
  have h₀ := congrFun hev 0
  have h₁ := congrFun hev 1
  rw [Matrix.mulVec_diagonal] at h₀ h₁
  change (if (0:Fin 2)=0 then (4:ℝ) else 1)*(v 0)=l*(v 0) at h₀
  change (if (1:Fin 2)=0 then (4:ℝ) else 1)*(v 1)=l*(v 1) at h₁
  norm_num at h₀ h₁
  have hu := (rightBasis z).orthonormal.1 j
  change ‖v‖=1 at hu
  have hs := EuclideanSpace.norm_sq_eq v
  simp only [hu,one_pow,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] at hs
  have coord (i k : Fin 2) : rightPart z j i k=(if i=0 then 2*v 0 else v 1)*v k := by
    change (inner ℝ v (z i) • v) k = _
    fin_cases i <;> simp [z,diagonalMatrix,PiLp.inner_apply]
  by_cases h : v 0=0
  · right
    have hv : v 1*v 1=1 := by nlinarith only [hs,h,congrArg (fun x : ℝ => x^2) h]
    apply PiLp.ext; intro i; apply PiLp.ext; intro k
    rw [coord]
    fin_cases i <;> fin_cases k <;> simp [diagonalMatrix,h,hv]
  · left
    have hl : l=4 := (h₀.resolve_right h).symm
    have h' : v 1=0 := by rw [hl] at h₁; linarith
    have hv : v 0*v 0=1 := by nlinarith only [hs,congrArg (fun x : ℝ => x^2) h']
    apply PiLp.ext; intro i; apply PiLp.ext; intro k
    rw [coord]
    fin_cases i <;> fin_cases k <;> simp [diagonalMatrix,h',mul_assoc,hv]

private theorem base_direction (a : ℝ) (k : ℕ) :
    direction (matrixComponents 2 2) k a (diagonalMatrix 2 1) =
      diagonalMatrix (response k (2*a)) (response k a) := by
  let z := diagonalMatrix 2 1
  have hrec := (matrixComponents 2 2).reconstruct z
  change ∑ j, rightPart z j=z at hrec
  rw [Fin.sum_univ_two] at hrec
  have hn₁ : ‖diagonalMatrix 2 0‖=2 := by nlinarith [diag_frob_sq 2 0,norm_nonneg (diagonalMatrix 2 0)]
  have hn₂ : ‖diagonalMatrix 0 1‖=1 := by nlinarith [diag_frob_sq 0 1,norm_nonneg (diagonalMatrix 0 1)]
  have sum_dirs :
      (response k (a*‖diagonalMatrix 2 0‖)/‖diagonalMatrix 2 0‖) • diagonalMatrix 2 0 +
      (response k (a*‖diagonalMatrix 0 1‖)/‖diagonalMatrix 0 1‖) • diagonalMatrix 0 1 =
      diagonalMatrix (response k (2*a)) (response k a) := by
    rw [hn₁,hn₂,mul_comm a 2,mul_one,div_one]
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    fin_cases i <;> fin_cases j <;> simp [diagonalMatrix]
  unfold direction; rw [Fin.sum_univ_two]
  change (response k (a*‖rightPart z 0‖)/‖rightPart z 0‖) • rightPart z 0 +
    (response k (a*‖rightPart z 1‖)/‖rightPart z 1‖) • rightPart z 1=_
  rcases base_parts 0 with h₀|h₀ <;> rcases base_parts 1 with h₁|h₁
  all_goals change rightPart z _ = _ at h₀ h₁
  · rw [h₀,h₁] at hrec
    have hh := congrArg (fun M : FMatrix 2 2 => M 1 1) hrec
    norm_num [z,diagonalMatrix] at hh
  · rw [h₀,h₁]; exact sum_dirs
  · rw [h₀,h₁,add_comm]; exact sum_dirs
  · rw [h₀,h₁] at hrec
    have hh := congrArg (fun M : FMatrix 2 2 => M 0 0) hrec
    norm_num [z,diagonalMatrix] at hh

/-- Identification of the full spectral matrix algorithm with both scalar training recursions. -/
theorem diagonal_trajectory (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t =
      diagonalMatrix (diagRun α ε K η t).1 (diagRun α ε K η t).2 := by
  let z := diagonalMatrix 2 1
  let A := fun _ : Fin 1 => z
  have hn : ‖z‖=Real.sqrt 5 := by
    have hh := diag_frob_sq 2 1
    have hs := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
    change ‖diagonalMatrix 2 1‖=Real.sqrt 5
    nlinarith [norm_nonneg (diagonalMatrix 2 1),Real.sqrt_nonneg 5]
  have hm (w : FMatrix 2 2) : meanData A α w=z := by
    simp [meanData,A,weight,(Real.exp_pos _).ne']
  have hl (w : Diagonal) : loss A α (diagonalMatrix w.1 w.2)=Real.exp (-score α w) := by
    simp only [loss,A,z,diagonal_score_formula]
    simp [score,diagonalMatrix]
  induction t with
  | zero =>
    change 0=diagonalMatrix 0 0
    apply PiLp.ext; intro i; apply PiLp.ext; intro j; simp [diagonalMatrix]
  | succ t ih =>
    let w := diagRun α ε K η t
    change run _ A 0 α ε K η t + η t • update _ A α ε (K t) (run _ A 0 α ε K η t)=_
    change run _ A 0 α ε K η t=diagonalMatrix w.1 w.2 at ih
    rw [ih]
    simp only [update,hm,hl]
    rw [hn,show z=diagonalMatrix 2 1 by rfl,base_direction]
    have hf : α*Real.exp (-score α w)/(ε+α*Real.exp (-score α w)*Real.sqrt 5)=input α ε w := by
      rw [Real.exp_neg,input]
      field_simp
      ring
    rw [hf]
    change _ = diagonalMatrix (w.1+η t*response (K t) (2*input α ε w)) (w.2+η t*response (K t) (input α ε w))
    apply PiLp.ext; intro i; apply PiLp.ext; intro j
    fin_cases i <;> fin_cases j <;> simp [diagonalMatrix]

theorem true_matrix_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (he : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hu : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1) := by
  obtain ⟨α,hα,h⟩ := unit_rise_obstruction he hη hz hin hu
  refine ⟨α,hα,?_⟩
  simpa only [diagonal_trajectory,diagonal_fraction] using h

theorem matrix_diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (he : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hz : Tendsto η atTop (𝓝 0)) (hin : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ C/α^2 := by
  simpa only [diagonal_trajectory,diagonal_fraction] using diagonal_rate hD hv he hη hz hin hg

end MuonMargin
