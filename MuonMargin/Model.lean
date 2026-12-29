module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Muon with prescribed inner counts and positive stabilization -/

@[expose] public section
open Filter
open scoped BigOperators Topology

namespace MuonMargin

/-- The exact slope of the implemented quintic at the origin. -/
noncomputable def slope : ℝ := 6889 / 2000

/-- The scalar polynomial applied to each normalized singular value. -/
noncomputable def quintic (s : ℝ) : ℝ := slope * s - 191 / 40 * s ^ 3 + 4063 / 2000 * s ^ 5

/-- Response of a singular value after the indicated finite number of inner steps. -/
noncomputable def response : ℕ → ℝ → ℝ
  | 0, s => s
  | k + 1, s => quintic (response k s)

/-- Accumulated outer step size strictly before iteration t. -/
def elapsed (η : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ Finset.range t, η j

/-- Tail bound on upward changes of the logarithmic amplification. -/
def BoundedRise (K : ℕ → ℕ) (η : ℕ → ℝ) (D v : ℝ) : Prop :=
  ∃ N, ∀ j t, N ≤ j → j ≤ t →
    Real.log slope * ((K t : ℝ) - (K j : ℝ)) ≤ D + v * (elapsed η t - elapsed η j)

/-- A bounded increase in inner count over each unit of accumulated outer step size. -/
def BoundedUnitRise (K : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∃ N, ∀ j t, N ≤ j → j ≤ t → elapsed η t - elapsed η j ≤ 1 →
    (K t : ℝ) - (K j : ℝ) ≤ B

/-- Diagonal parameter entries for the signed sample α diag(2,1). -/
abbrev Diagonal := ℝ × ℝ

def score (α : ℝ) (w : Diagonal) : ℝ := α * (2 * w.1 + w.2)

/-- Smaller singular input of the negative gradient after adding the fixed stabilizer. -/
noncomputable def input (α ε : ℝ) (w : Diagonal) : ℝ :=
  α / (Real.sqrt 5 * α + ε * Real.exp (score α w))

/-- One full Muon step with the original quintic on the two diagonal entries. -/
noncomputable def diagStep (α ε η : ℝ) (k : ℕ) (w : Diagonal) : Diagonal :=
  (w.1 + η * response k (2 * input α ε w), w.2 + η * response k (input α ε w))

/-- Actual iterates from the zero matrix, on one example and with no momentum. -/
noncomputable def diagRun (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) : ℕ → Diagonal
  | 0 => (0, 0)
  | t + 1 => diagStep α ε (η t) (K t) (diagRun α ε K η t)

/-- The attained margin divided by the optimal spectral margin of α diag(2,1). -/
noncomputable def marginFraction (w : Diagonal) : ℝ :=
  (2 * w.1 + w.2) / (3 * max |w.1| |w.2|)

/-- The orthogonal components of a matrix gradient, or of a vector in a real
inner-product space. Right singular vectors give the concrete matrix instance below. -/
structure Components (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℕ) where
  part : E → Fin r → E
  reconstruct : ∀ x, ∑ j, part x j = x
  orthogonal : ∀ x i j, i ≠ j → inner ℝ (part x i) (part x j) = 0

section Sample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n r : ℕ}

/-- Full-batch exponential loss on the dilated signed examples. -/
noncomputable def loss (A : Fin (n+1) → E) (α : ℝ) (w : E) : ℝ :=
  (∑ i, Real.exp (-α*inner ℝ (A i) w))/(n+1:ℕ)

noncomputable def weight (A : Fin (n+1) → E) (α : ℝ) (w : E) (i : Fin (n+1)) : ℝ :=
  Real.exp (-α*inner ℝ (A i) w)/(∑ j, Real.exp (-α*inner ℝ (A j) w))

noncomputable def meanData (A : Fin (n+1) → E) (α : ℝ) (w : E) : E :=
  ∑ i, weight A α w i • A i

/-- Singular-value response in the direction of a nonzero singular component.
For a zero component, both the scalar update and the term in the sum are zero. -/
noncomputable def direction (P : Components E r) (k : ℕ) (a : ℝ) (z : E) : E :=
  ∑ j, (response k (a*‖P.part z j‖)/‖P.part z j‖) • P.part z j

noncomputable def update (P : Components E r) (A : Fin (n+1) → E)
    (α ε : ℝ) (k : ℕ) (w : E) : E :=
  let z := meanData A α w
  let β := α*loss A α w
  direction P k (β/(ε+β*‖z‖)) z

/-- Full training recurrence, from an arbitrary specified initial parameter. -/
noncomputable def run (P : Components E r) (A : Fin (n+1) → E) (w₀ : E)
    (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) : ℕ → E
  | 0 => w₀
  | t+1 => let w := run P A w₀ α ε K η t
           w + η t • update P A α ε (K t) w

/-- A unit separator attaining the maximum possible Frobenius margin.
The last inequality is the homogeneous form of optimality on the unit ball. -/
def MaxMargin (A : Fin (n+1) → E) (u : E) (g : ℝ) : Prop :=
  0 < g ∧ ‖u‖=1 ∧ (∀ i, g ≤ inner ℝ (A i) u) ∧
    ∀ w : E, ∃ i, inner ℝ (A i) w ≤ g*‖w‖

noncomputable def normalized (w : E) : E := ‖w‖⁻¹ • w

end Sample

/-- Rectangular real matrices with their Frobenius inner product, represented as rows. -/
abbrev FMatrix (m n : ℕ) := PiLp 2 (fun _ : Fin m => EuclideanSpace ℝ (Fin n))

noncomputable def rowMatrix {m n : ℕ} (z : FMatrix m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => z i j

/-- Right singular vectors from the spectral theorem for the Gram matrix. -/
noncomputable def rightBasis {m n : ℕ} (z : FMatrix m n) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isHermitian_conjTranspose_mul_self (rowMatrix z)).eigenvectorBasis

/-- Rank-one singular component along one right singular vector. -/
noncomputable def rightPart {m n : ℕ} (z : FMatrix m n) (j : Fin n) : FMatrix m n :=
  WithLp.toLp 2 fun i => (inner ℝ (rightBasis z j) (z i)) • rightBasis z j

/-- Spectral splitting for arbitrary real rectangular matrices, including rank-deficient ones. -/
noncomputable def matrixComponents (m n : ℕ) : Components (FMatrix m n) n where
  part := rightPart
  reconstruct z := by
    apply PiLp.ext
    intro i
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    exact (rightBasis z).sum_repr' (z i)
  orthogonal z j k hjk := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    change inner ℝ (_ • rightBasis z j) (_ • rightBasis z k) = 0
    simp [real_inner_smul_left,real_inner_smul_right,
      (orthonormal_iff_ite.mp (rightBasis z).orthonormal j k),hjk]

/-- The actual matrix as a Euclidean linear operator between its column and row spaces. -/
noncomputable def asOperator (m n : ℕ) :
    FMatrix m n →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  let e : FMatrix m n →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := rowMatrix, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toEuclideanLin.toLinearMap.comp e)

noncomputable def opNorm {m n : ℕ} (w : FMatrix m n) : ℝ := ‖asOperator m n w‖

noncomputable def minScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (A : Fin (n+1) → E) (w : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => inner ℝ (A i) w

/-- Margin measured on the operator-norm unit ball. -/
noncomputable def spectralScore {m n r : ℕ} (A : Fin (n+1) → FMatrix m r) (w : FMatrix m r) : ℝ :=
  minScore A w / opNorm w

/-- A two-by-two matrix with the specified diagonal. -/
noncomputable def diagonalMatrix (a b : ℝ) : FMatrix 2 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => if i=j then (if i=0 then a else b) else 0

/-- A square test matrix with leading diagonal entry a and all remaining diagonal entries one. -/
noncomputable def axisMatrix (q : ℕ) (a : ℝ) : FMatrix (q+1) (q+1) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => if i=j then (if i=0 then a else 1) else 0

end MuonMargin

@[expose] public section
namespace MuonMargin

/-- The paper's three-parameter family, including Jordan's quintic. -/
def polynomialQuintic (a b c s : ℝ) : ℝ := a * s - b * s ^ 3 + c * s ^ 5

/-- Best uniform cubic coefficient for the amplified input. -/
noncomputable def cubicConstant (a b : ℝ) : ℝ := b / (a * (a ^ 2 - 1))

/-- The classical cubic Newton–Schulz update. -/
noncomputable def newtonSchulz (s : ℝ) : ℝ := (3*s - s^3)/2

/-- Apply the scalar response to each singular value of a real rectangular matrix. -/
noncomputable def spectralMap {m r : ℕ} (f : ℝ → ℝ) (z : FMatrix m r) : FMatrix m r :=
  ∑ j, (f ‖rightPart z j‖ / ‖rightPart z j‖) • rightPart z j

/-- Polynomial Muon on the exponential loss, with the stabilizer outside the Frobenius norm. -/
noncomputable def polynomialUpdate {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (ε : ℝ) (k : ℕ) (w : FMatrix m r) : FMatrix m r :=
  let z := meanData A 1 w
  let L := loss A 1 w
  spectralMap (fun s ↦ p^[k] ((L / (ε + L * ‖z‖)) * s)) z

/-- Matrix trajectory (the update in Section 1 of the manuscript). -/
noncomputable def polynomialRun {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) : ℕ → FMatrix m r
  | 0 => w₀
  | t+1 => let w := polynomialRun p A w₀ ε K η t
           w + η t • polynomialUpdate p A ε (K t) w

/-- The operator-norm max-margin value, including its defining optimality property. -/
def SpectralOptimum {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (g : ℝ) : Prop :=
  (∃ v, opNorm v ≤ 1 ∧ ∀ i, g ≤ inner ℝ (A i) v) ∧
    ∀ w, minScore A w ≤ g * opNorm w

/-- Maximum nuclear norm of a signed example. The column index includes zero singular values. -/
noncomputable def nuclearRadius {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, ‖rightPart (A i) j‖)

/-- The two rates in the paper, with a single finite constant and the stated order of time. -/
def RecoveryRate {m r n : ℕ} (A : Fin (n+1) → FMatrix m r) (w : ℕ → FMatrix m r)
    (η : ℕ → ℝ) (μ g : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ t in atTop,
    |(-Real.log (loss A 1 (w t))) - μ*g*elapsed η t| ≤ C ∧
    0 ≤ g - spectralScore A (w t) ∧ g - spectralScore A (w t) ≤ C / elapsed η t

noncomputable def harmonicStep (h : ℝ) (t : ℕ) : ℝ := h/((t:ℝ)+1)

noncomputable def fixedCount (t : ℕ) : ℕ := ⌈Real.log ((t:ℝ)+2)^2⌉₊

noncomputable def cubicCount (t : ℕ) : ℕ := ⌈2*Real.log ((t:ℝ)+2)/Real.log (3/2)⌉₊

/-- Average of four successive responses, starting with the initial value. -/
noncomputable def fourMean (p : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s + p s + p^[2] s + p^[3] s)/4

/-- The polar factor of the compact singular decomposition, zero on the kernel. -/
noncomputable def compactPolar {m r : ℕ} (z : FMatrix m r) : FMatrix m r :=
  spectralMap (fun _ ↦ 1) z

end MuonMargin

@[expose] public section
open Filter MeasureTheory
open scoped Topology
namespace MuonMargin

def ScheduleRecovery {m r n : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (w : FMatrix m r) (ε μ g : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) : Prop :=
  (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto (elapsed η) atTop atTop ∧
    RecoveryRate A (polynomialRun p A w ε K η) η μ g

/-- Both the counts and the Borel probability law on outer step sizes are fixed
before the sizes of the matrices, the sample, and the initialization are specified. -/
def PrescribedRecovery (p : ℝ → ℝ) (ε μ : ℝ) : Prop :=
  ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∃ law : Measure (ℕ → ℝ), IsProbabilityMeasure law ∧
    ∀ (m r n : ℕ) (A : Fin (n+1) → FMatrix m r), (∃ v, ∀ i, 0 < inner ℝ (A i) v) →
      ∀ w : FMatrix m r, ∃ g > (0:ℝ), SpectralOptimum A g ∧
        (∀ᵐ η ∂law, ScheduleRecovery p A w ε μ g K η) ∧ ∃ η, ScheduleRecovery p A w ε μ g K η

end MuonMargin

namespace MuonMargin

/-- The examples share score one at the candidate limiting direction diag(1,τ). -/
noncomputable def trapExample (τ b : ℝ) : FMatrix 2 2 := diagonalMatrix (1 - τ*b) b

/-- The two examples have different slopes in the coordinate transverse to diag(1,τ). -/
noncomputable def trapSample (τ l h : ℝ) (i : Fin 2) : FMatrix 2 2 :=
  trapExample τ (if i = 0 then l else h)

end MuonMargin
