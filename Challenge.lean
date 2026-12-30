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

public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin.Palomar

private axiom ref_matrix_dilation {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (hsep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v) :
    ∃ u g, MaxMargin A u g ∧ ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop,
      let w := run (matrixComponents m (r+1)) A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ‖normalized (w t)-u‖ ≤ C/α
/-- Large-scale selection of the Frobenius direction and vanishing loss for every finite strictly separable rectangular matrix sample. -/
theorem matrix_dilation {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (hsep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v) :
    ∃ u g, MaxMargin A u g ∧ ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop,
      let w := run (matrixComponents m (r+1)) A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ‖normalized (w t)-u‖ ≤ C/α :=
  ref_matrix_dilation A hsep w₀ he hD hv hη hz hin hg

private axiom ref_matrix_slow {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (hsep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    ∃ u g, MaxMargin A u g ∧
      let w := run (matrixComponents m (r+1)) A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
        Tendsto (fun t => normalized (w t)) atTop (𝓝 u)
/-- Exact convergence to the Frobenius maximizing direction at every fixed data scale under arbitrarily slow late rises. -/
theorem matrix_slow {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (hsep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    ∃ u g, MaxMargin A u g ∧
      let w := run (matrixComponents m (r+1)) A w₀ α ε K η
      Tendsto (fun t => loss A α (w t)) atTop (𝓝 0) ∧
        Tendsto (fun t => normalized (w t)) atTop (𝓝 u) :=
  ref_matrix_slow A hsep w₀ hα he hD hη hz hin hg

private axiom ref_spectral_dilation {m r n : ℕ} {A : Fin (n+1) → FMatrix m (r+1)} {u : FMatrix m (r+1)}
    {g : ℝ} (h : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |spectralScore A (run (matrixComponents m (r+1)) A w₀ α ε K η t)-g/opNorm u| < b
/-- The two-scale limit of the actual spectral margin for each fixed finite sample. -/
theorem spectral_dilation {m r n : ℕ} {A : Fin (n+1) → FMatrix m (r+1)} {u : FMatrix m (r+1)}
    {g : ℝ} (h : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |spectralScore A (run (matrixComponents m (r+1)) A w₀ α ε K η t)-g/opNorm u| < b :=
  ref_spectral_dilation h w₀ he hD hv hη hz hin hg hb

private axiom ref_dimension_ratio {m r n : ℕ} {A : Fin (n+1) → FMatrix m r} {u : FMatrix m r} {g : ℝ}
    (h : MaxMargin A u g) (w : FMatrix m r) (hw : opNorm w ≤ 1) :
    (2/(1+Real.sqrt (min m r)))*minScore A w ≤ g/opNorm u
/-- The sharp dimension-dependent lower bound on the selected fraction, for every signed sample and every operator-unit competitor. -/
theorem dimension_ratio {m r n : ℕ} {A : Fin (n+1) → FMatrix m r} {u : FMatrix m r} {g : ℝ}
    (h : MaxMargin A u g) (w : FMatrix m r) (hw : opNorm w ≤ 1) :
    (2/(1+Real.sqrt (min m r)))*minScore A w ≤ g/opNorm u :=
  ref_dimension_ratio h w hw

private axiom ref_axis_optimum (q : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∀ w : FMatrix (q+1) (q+1), opNorm w ≤ 1 → inner ℝ (axisMatrix q a) w ≤ a+q) ∧
    opNorm (axisMatrix q 1)=1 ∧ inner ℝ (axisMatrix q a) (axisMatrix q 1)=a+q
/-- Optimality of the identity on the full operator-norm unit ball for the extremal single-matrix sample. -/
theorem axis_optimum (q : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∀ w : FMatrix (q+1) (q+1), opNorm w ≤ 1 → inner ℝ (axisMatrix q a) w ≤ a+q) ∧
    opNorm (axisMatrix q 1)=1 ∧ inner ℝ (axisMatrix q a) (axisMatrix q 1)=a+q :=
  ref_axis_optimum q ha

private axiom ref_extremal_margin_fraction (q : ℕ) {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    let a := 1+Real.sqrt (q+1:ℕ)
    let A := fun _ : Fin 1 => axisMatrix q a
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
      |spectralScore A w/(a+q)-2/(1+Real.sqrt (q+1:ℕ))| < b
/-- Attainment of two divided by one plus the square root of the dimension in the large-scale limit of actual matrix iterates. -/
theorem extremal_margin_fraction (q : ℕ) {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    let a := 1+Real.sqrt (q+1:ℕ)
    let A := fun _ : Fin 1 => axisMatrix q a
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
      |spectralScore A w/(a+q)-2/(1+Real.sqrt (q+1:ℕ))| < b :=
  ref_extremal_margin_fraction q he hD hv hη hz hin hg hb

private axiom ref_arbitrarily_small_fraction {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∃ q : ℕ, ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let a := 1+Real.sqrt (q+1:ℕ)
      let A := fun _ : Fin 1 => axisMatrix q a
      let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
      spectralScore A w/(a+q) < b
/-- Failure of every proposed dimension-independent positive margin fraction on an explicit finite square sample. -/
theorem arbitrarily_small_fraction {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∃ q : ℕ, ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let a := 1+Real.sqrt (q+1:ℕ)
      let A := fun _ : Fin 1 => axisMatrix q a
      let w := run (matrixComponents (q+1) (q+1)) A 0 α ε K η t
      spectralScore A w/(a+q) < b :=
  ref_arbitrarily_small_fraction he hD hv hη hz hin hg hb

private axiom ref_slow_spectral_margin {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    {u : FMatrix m (r+1)} {g : ℝ} (hm : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    let w := run (matrixComponents m (r+1)) A w₀ α ε K η
    Tendsto (fun t => spectralScore A (w t)) atTop (𝓝 (g/opNorm u))
/-- The limiting margin in the operator norm in the slow-rise part of the main theorem. -/
theorem slow_spectral_margin {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    {u : FMatrix m (r+1)} {g : ℝ} (hm : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    let w := run (matrixComponents m (r+1)) A w₀ α ε K η
    Tendsto (fun t => spectralScore A (w t)) atTop (𝓝 (g/opNorm u)) :=
  ref_slow_spectral_margin A hm w₀ hα he hD hη hz hin hg

private axiom ref_true_matrix_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (he : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hu : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1)
/-- A bounded unit-interval rise precludes universal spectral recovery for the full rectangular-matrix Muon algorithm. -/
theorem true_matrix_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (he : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hu : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1) :=
  ref_true_matrix_obstruction he hη hz hin hu

private axiom ref_matrix_diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (he : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hz : Tendsto η atTop (𝓝 0)) (hin : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ C/α^2
/-- The uniform quadratic large-scale estimate about five sixths for the actual full matrix iterates on the diagonal sample. -/
theorem matrix_diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (he : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hz : Tendsto η atTop (𝓝 0)) (hin : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ C/α^2 :=
  ref_matrix_diagonal_rate hD hv he hη hz hin hg

private axiom ref_diagonal_optimum :
    (∀ w : FMatrix 2 2, opNorm w ≤ 1 → inner ℝ (diagonalMatrix 2 1) w ≤ 3) ∧
    opNorm (diagonalMatrix 1 1)=1 ∧ inner ℝ (diagonalMatrix 2 1) (diagonalMatrix 1 1)=3
/-- The spectral optimum of three on the example, over the full operator-norm unit ball. -/
theorem diagonal_optimum :
    (∀ w : FMatrix 2 2, opNorm w ≤ 1 → inner ℝ (diagonalMatrix 2 1) w ≤ 3) ∧
    opNorm (diagonalMatrix 1 1)=1 ∧ inner ℝ (diagonalMatrix 2 1) (diagonalMatrix 1 1)=3 :=
  ref_diagonal_optimum

private axiom ref_diagonal_trajectory (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t =
      diagonalMatrix (diagRun α ε K η t).1 (diagRun α ε K η t).2
/-- The two diagonal entry recurrences exactly reproduce the singular-value update at every training iteration. -/
theorem diagonal_trajectory (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t =
      diagonalMatrix (diagRun α ε K η t).1 (diagRun α ε K η t).2 :=
  ref_diagonal_trajectory α ε K η t

private axiom ref_logarithmic_obstruction {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε
        (fun j : ℕ => ⌈c*Real.log ((j:ℝ)+2)⌉₊) (fun j : ℕ => a/((j:ℝ)+1)) t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1)
/-- A rescaling defeats every fixed coefficient pair in the logarithmic-count and harmonic-step schedule. -/
theorem logarithmic_obstruction {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε
        (fun j : ℕ => ⌈c*Real.log ((j:ℝ)+2)⌉₊) (fun j : ℕ => a/((j:ℝ)+1)) t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1) :=
  ref_logarithmic_obstruction ha hc he

private axiom ref_sqrt_log_counts {a : ℝ} (ha : 0 < a) (v : ℝ) (hv : 0 < v) :
    BoundedRise (fun t : ℕ => ⌈Real.sqrt (Real.log ((t:ℝ)+2))⌉₊)
      (fun t : ℕ => a/((t:ℝ)+1)) (Real.log slope) v
/-- The growing square-root-logarithmic schedule satisfies the slow-rise hypothesis with a common additive allowance. -/
theorem sqrt_log_counts {a : ℝ} (ha : 0 < a) (v : ℝ) (hv : 0 < v) :
    BoundedRise (fun t : ℕ => ⌈Real.sqrt (Real.log ((t:ℝ)+2))⌉₊)
      (fun t : ℕ => a/((t:ℝ)+1)) (Real.log slope) v :=
  ref_sqrt_log_counts ha v hv

private axiom ref_response_bounds (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ response k s ∧ response k s ≤ 5/4 ∧ response k s ≤ slope^k*s ∧
      slope^k*s-(slope^k*s)^3 ≤ response k s
/-- Uniform Taylor, linear and invariant-interval bounds for every quintic iterate. -/
theorem response_bounds (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ response k s ∧ response k s ≤ 5/4 ∧ response k s ≤ slope^k*s ∧
      slope^k*s-(slope^k*s)^3 ≤ response k s :=
  ref_response_bounds k hs hs'

private axiom ref_response_threshold (k : ℕ) {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hx : b ≤ slope^k*s) : b/2 ≤ response k s
/-- Positive response once the amplified singular input reaches a small threshold. -/
theorem response_threshold (k : ℕ) {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hx : b ≤ slope^k*s) : b/2 ≤ response k s :=
  ref_response_threshold k hs hs' hb hb' hx

private axiom ref_boundedRise_of_unit {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hsmall : ∀ᶠ t in atTop, η t ≤ 1/2) (hu : BoundedUnitRise K η) :
    ∃ D v : ℝ, 0 ≤ D ∧ 0 < v ∧ BoundedRise K η D v
/-- Equivalence used to pass from unit intervals to the linear count-growth condition, in the nontrivial direction. -/
theorem boundedRise_of_unit {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hsmall : ∀ᶠ t in atTop, η t ≤ 1/2) (hu : BoundedUnitRise K η) :
    ∃ D v : ℝ, 0 ≤ D ∧ 0 < v ∧ BoundedRise K η D v :=
  ref_boundedRise_of_unit hη hsmall hu

private axiom ref_log_barrier {K : ℕ → ℕ} {η L : ℕ → ℝ} {D v c u : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop)
    (hgrowth : BoundedRise K η D v)
    (hsmall : ∀ᶠ t in atTop, 2*v*η t ≤ 1)
    (hrise : ∀ᶠ t in atTop, L (t+1)-L t ≤ v*η t)
    (hdrop : ∀ᶠ t in atTop, u ≤ c+Real.log slope*(K t:ℝ)+L t →
      L (t+1)-L t ≤ -2*v*η t) :
    ∀ᶠ t in atTop, c+Real.log slope*(K t:ℝ)+L t ≤ u+D+1
/-- Last-crossing estimate on amplified log loss under the stated one-step inequalities. -/
theorem log_barrier {K : ℕ → ℕ} {η L : ℕ → ℝ} {D v c u : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop)
    (hgrowth : BoundedRise K η D v)
    (hsmall : ∀ᶠ t in atTop, 2*v*η t ≤ 1)
    (hrise : ∀ᶠ t in atTop, L (t+1)-L t ≤ v*η t)
    (hdrop : ∀ᶠ t in atTop, u ≤ c+Real.log slope*(K t:ℝ)+L t →
      L (t+1)-L t ≤ -2*v*η t) :
    ∀ᶠ t in atTop, c+Real.log slope*(K t:ℝ)+L t ≤ u+D+1 :=
  ref_log_barrier hD hv hη hinfty hgrowth hsmall hrise hdrop

private axiom ref_quintic_cubic_estimate {a b c M s : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : Set.MapsTo (polynomialQuintic a b c) (Set.Icc 0 M) (Set.Icc 0 M))
    (hbc : c * M ^ 2 ≤ b) (hs : s ∈ Set.Icc 0 M) (k : ℕ) :
    let d := (polynomialQuintic a b c)^[k] s
    0 ≤ d ∧ d ≤ M ∧ d ≤ a ^ k * s ∧
      a ^ k * s - d ≤ cubicConstant a b * ((a ^ k) ^ 3 - a ^ k) * s ^ 3
theorem quintic_cubic_estimate {a b c M s : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : Set.MapsTo (polynomialQuintic a b c) (Set.Icc 0 M) (Set.Icc 0 M))
    (hbc : c * M ^ 2 ≤ b) (hs : s ∈ Set.Icc 0 M) (k : ℕ) :
    let d := (polynomialQuintic a b c)^[k] s
    0 ≤ d ∧ d ≤ M ∧ d ≤ a ^ k * s ∧
      a ^ k * s - d ≤ cubicConstant a b * ((a ^ k) ^ 3 - a ^ k) * s ^ 3 :=
  @ref_quintic_cubic_estimate a b c M s ha hb hc hM hbc hs k

private axiom ref_quintic_cubic_optimal {a b c C : ℝ} (ha : 1 < a)
    (h : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      a ^ k * s - (polynomialQuintic a b c)^[k] s ≤ C * (a ^ k * s)^3) :
    cubicConstant a b ≤ C
theorem quintic_cubic_optimal {a b c C : ℝ} (ha : 1 < a)
    (h : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      a ^ k * s - (polynomialQuintic a b c)^[k] s ≤ C * (a ^ k * s)^3) :
    cubicConstant a b ≤ C :=
  @ref_quintic_cubic_optimal a b c C ha h

private axiom ref_jordan_iterate (k : ℕ) (s : ℝ) :
    (polynomialQuintic slope (191 / 40) (4063 / 2000))^[k] s = response k s
theorem jordan_iterate (k : ℕ) (s : ℝ) :
    (polynomialQuintic slope (191 / 40) (4063 / 2000))^[k] s = response k s :=
  @ref_jordan_iterate k s

private axiom ref_fixed_scalar {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    {a b : ℝ} (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s*(1-p^[k] s) ≤ q^k
theorem fixed_scalar {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    {a b : ℝ} (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s*(1-p^[k] s) ≤ q^k :=
  @ref_fixed_scalar p hp hm h₀ h₁ hi a b ha hb ha' hb'

private axiom ref_newton_comparison {p : ℝ → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : s*(1-p^[k] s) ≤ (2/3 : ℝ)^k
theorem newton_comparison {p : ℝ → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : s*(1-p^[k] s) ≤ (2/3 : ℝ)^k :=
  @ref_newton_comparison p hc k s hs

private axiom ref_polynomialRun_jordan {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    polynomialRun (polynomialQuintic slope (191/40) (4063/2000)) A w₀ ε K η t =
      run (matrixComponents m r) A w₀ 1 ε K η t
theorem polynomialRun_jordan {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    polynomialRun (polynomialQuintic slope (191/40) (4063/2000)) A w₀ ε K η t =
      run (matrixComponents m r) A w₀ 1 ε K η t :=
  @ref_polynomialRun_jordan m r n A w₀ ε K η t

private axiom ref_fixed_point_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h a b : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε fixedCount (harmonicStep h)) (harmonicStep h) 1 g
theorem fixed_point_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h a b : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε fixedCount (harmonicStep h)) (harmonicStep h) 1 g :=
  @ref_fixed_point_recovery m r n p A hs w₀ ε h a b hε hh hp hm h₀ h₁ hi ha hb ha' hb'

private axiom ref_newton_comparison_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε cubicCount (harmonicStep h)) (harmonicStep h) 1 g
theorem newton_comparison_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε cubicCount (harmonicStep h)) (harmonicStep h) 1 g :=
  @ref_newton_comparison_recovery m r n p A hs w₀ ε h hε hh hr hc

private axiom ref_newton_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun newtonSchulz A w₀ ε cubicCount (harmonicStep h))
        (harmonicStep h) 1 g
theorem newton_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun newtonSchulz A w₀ ε cubicCount (harmonicStep h))
        (harmonicStep h) 1 g :=
  @ref_newton_recovery m r n A hs w₀ ε h hε hh hr

private axiom ref_four_phase_mean {p : ℝ → ℝ} (hp : Continuous p) {s ξ : ℝ}
    (hξ : p^[4] ξ = ξ) (h : Tendsto (fun t : ℕ ↦ p^[4*t] s) atTop (𝓝 ξ)) (i : ℕ) :
    Tendsto (fun t : ℕ ↦ fourMean p (p^[4*t+i] s)) atTop (𝓝 (fourMean p ξ))
theorem four_phase_mean {p : ℝ → ℝ} (hp : Continuous p) {s ξ : ℝ}
    (hξ : p^[4] ξ = ξ) (h : Tendsto (fun t : ℕ ↦ p^[4*t] s) atTop (𝓝 ξ)) (i : ℕ) :
    Tendsto (fun t : ℕ ↦ fourMean p (p^[4*t+i] s)) atTop (𝓝 (fourMean p ξ)) :=
  @ref_four_phase_mean p hp s ξ hξ h i

private axiom ref_four_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 →
      Tendsto (fun k : ℕ ↦ fourMean p (p^[4*k] (a*‖rightPart z j‖))) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ (4:ℝ)⁻¹ • ∑ i ∈ Finset.range 4,
      spectralMap (fun s ↦ p^[4*k+i] (a*s)) z) atTop (𝓝 (μ • compactPolar z))
theorem four_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 →
      Tendsto (fun k : ℕ ↦ fourMean p (p^[4*k] (a*‖rightPart z j‖))) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ (4:ℝ)⁻¹ • ∑ i ∈ Finset.range 4,
      spectralMap (fun s ↦ p^[4*k+i] (a*s)) z) atTop (𝓝 (μ • compactPolar z)) :=
  @ref_four_average_polar m r z p a μ h

private axiom ref_jordan_four_cycle :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000),
      quintic^[4] ξ = ξ ∧ quintic ξ ≠ ξ ∧ quintic^[2] ξ ≠ ξ ∧
      fourMean quintic ξ ∈ Set.Ioo (903/1000:ℝ) (905/1000) ∧
      ∀ s ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), ∀ i : ℕ,
        Tendsto (fun k : ℕ ↦ fourMean quintic (quintic^[4*k+i] s)) atTop (𝓝 (fourMean quintic ξ))
theorem jordan_four_cycle :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000),
      quintic^[4] ξ = ξ ∧ quintic ξ ≠ ξ ∧ quintic^[2] ξ ≠ ξ ∧
      fourMean quintic ξ ∈ Set.Ioo (903/1000:ℝ) (905/1000) ∧
      ∀ s ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), ∀ i : ℕ,
        Tendsto (fun k : ℕ ↦ fourMean quintic (quintic^[4*k+i] s)) atTop (𝓝 (fourMean quintic ξ)) :=
  @ref_jordan_four_cycle

private axiom ref_orbit_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ)
    (I : ℕ → Finset ℕ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] (a*‖rightPart z j‖)) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ • ∑ i ∈ I k,
      spectralMap (fun s ↦ p^[i] (a*s)) z) atTop (𝓝 (μ • compactPolar z))
theorem orbit_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ)
    (I : ℕ → Finset ℕ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] (a*‖rightPart z j‖)) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ • ∑ i ∈ I k,
      spectralMap (fun s ↦ p^[i] (a*s)) z) atTop (𝓝 (μ • compactPolar z)) :=
  @ref_orbit_average_polar m r z p I a μ h

private axiom ref_exists_balanced_count {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Finset ℕ} (hI : I.Nonempty) (v : ℕ → E) (z u : E) (q : ℝ) :
    let D := (I.card : ℝ)⁻¹ • ∑ i ∈ I, v i
    ∃ i ∈ I, inner ℝ z (v i-D) + q*inner ℝ u (v i-D) ≤ 0
theorem exists_balanced_count {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Finset ℕ} (hI : I.Nonempty) (v : ℕ → E) (z u : E) (q : ℝ) :
    let D := (I.card : ℝ)⁻¹ • ∑ i ∈ I, v i
    ∃ i ∈ I, inner ℝ z (v i-D) + q*inner ℝ u (v i-D) ≤ 0 :=
  @ref_exists_balanced_count E _ _ I hI v z u q

private axiom ref_feedback_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z v : ℕ → E} {q c η : ℕ → ℝ} {B C : ℝ}
    (hZ : Z 0 = 0) (hq : q 0 = 0) (hη : ∀ t, 0 ≤ η t)
    (zstep : ∀ t, Z (t+1) = Z t + η t • v t) (qstep : ∀ t, q (t+1) = q t + η t*c t)
    (choice : ∀ t, inner ℝ (Z t) (v t) + q t*c t ≤ 0)
    (hv : ∀ t, ‖v t‖^2 + (c t)^2 ≤ B) (hB : 0 ≤ B)
    (budget : ∀ t, ∑ i ∈ Finset.range t, (η i)^2 ≤ C) :
    ∀ t, ‖Z t‖^2 + (q t)^2 ≤ B*C
theorem feedback_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z v : ℕ → E} {q c η : ℕ → ℝ} {B C : ℝ}
    (hZ : Z 0 = 0) (hq : q 0 = 0) (hη : ∀ t, 0 ≤ η t)
    (zstep : ∀ t, Z (t+1) = Z t + η t • v t) (qstep : ∀ t, q (t+1) = q t + η t*c t)
    (choice : ∀ t, inner ℝ (Z t) (v t) + q t*c t ≤ 0)
    (hv : ∀ t, ‖v t‖^2 + (c t)^2 ≤ B) (hB : 0 ≤ B)
    (budget : ∀ t, ∑ i ∈ Finset.range t, (η i)^2 ≤ C) :
    ∀ t, ‖Z t‖^2 + (q t)^2 ≤ B*C :=
  @ref_feedback_energy E _ _ Z v q c η B C hZ hq hη zstep qstep choice hv hB budget

private axiom ref_feedback_recovery_everywhere {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M)
    (hm : Set.MapsTo p (Set.Icc 0 M) (Set.Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ s ∈ Set.Ioo (0:ℝ) 1, Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)) :
    ∃ h > (0:ℝ), ∃ g > (0:ℝ), SpectralOptimum A g ∧ ∃ K : ℕ → ℕ,
      (∀ t, t ≤ K t) ∧ RecoveryRate A (polynomialRun p A w₀ ε K (harmonicStep h))
        (harmonicStep h) μ g
theorem feedback_recovery_everywhere {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M)
    (hm : Set.MapsTo p (Set.Icc 0 M) (Set.Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ s ∈ Set.Ioo (0:ℝ) 1, Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)) :
    ∃ h > (0:ℝ), ∃ g > (0:ℝ), SpectralOptimum A g ∧ ∃ K : ℕ → ℕ,
      (∀ t, t ≤ K t) ∧ RecoveryRate A (polynomialRun p A w₀ ε K (harmonicStep h))
        (harmonicStep h) μ g :=
  @ref_feedback_recovery_everywhere m r n A hs w₀ p I ε μ M hε hμ hM hm hn hi good

private axiom ref_jordan_three_limiting_means :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), quintic^[4] ξ = ξ ∧
    ∃ z ∈ Set.Icc (8680257976/10^10:ℝ) (8680257977/10^10), quintic z = z ∧
    ∃ w ∈ Set.Icc (7092644739/10^10:ℝ) (7092644741/10^10), quintic (quintic w) = w ∧
      let μ := fourMean quintic ξ
      let ν := (w+quintic w)/2
      let limit (s a : ℝ) := Tendsto (fun n : ℕ ↦ fourMean quintic (quintic^[n] s)) atTop (𝓝 a)
      μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8) ∧
      ν ∈ Set.Icc (90662070/10^8:ℝ) (90662073/10^8) ∧
      limit ξ μ ∧ limit z z ∧ limit w ν ∧
      (∀ s ∈ Set.Ioo (0:ℝ) 1,
        (limit s μ ↔ ∀ n : ℕ, quintic^[n] s ≠ z ∧ quintic^[n] s ≠ w ∧ quintic^[n] s ≠ quintic w) ∧
        (limit s z ↔ ∃ n : ℕ, quintic^[n] s = z) ∧
        (limit s ν ↔ ∃ n : ℕ, quintic^[n] s = w ∨ quintic^[n] s = quintic w)) ∧
      {s ∈ Set.Ioo (0:ℝ) 1 | ¬ limit s μ}.Countable
theorem jordan_three_limiting_means :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), quintic^[4] ξ = ξ ∧
    ∃ z ∈ Set.Icc (8680257976/10^10:ℝ) (8680257977/10^10), quintic z = z ∧
    ∃ w ∈ Set.Icc (7092644739/10^10:ℝ) (7092644741/10^10), quintic (quintic w) = w ∧
      let μ := fourMean quintic ξ
      let ν := (w+quintic w)/2
      let limit (s a : ℝ) := Tendsto (fun n : ℕ ↦ fourMean quintic (quintic^[n] s)) atTop (𝓝 a)
      μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8) ∧
      ν ∈ Set.Icc (90662070/10^8:ℝ) (90662073/10^8) ∧
      limit ξ μ ∧ limit z z ∧ limit w ν ∧
      (∀ s ∈ Set.Ioo (0:ℝ) 1,
        (limit s μ ↔ ∀ n : ℕ, quintic^[n] s ≠ z ∧ quintic^[n] s ≠ w ∧ quintic^[n] s ≠ quintic w) ∧
        (limit s z ↔ ∃ n : ℕ, quintic^[n] s = z) ∧
        (limit s ν ↔ ∃ n : ℕ, quintic^[n] s = w ∨ quintic^[n] s = quintic w)) ∧
      {s ∈ Set.Ioo (0:ℝ) 1 | ¬ limit s μ}.Countable :=
  ref_jordan_three_limiting_means

open MeasureTheory

private axiom ref_feedback_recovery_ae {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r)
    (p : ℝ → ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M)
    (hm : Set.MapsTo p (Set.Icc 0 M) (Set.Icc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0:ℝ) 1)), Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] s) atTop (𝓝 μ)) :
    ∃ g > (0:ℝ), SpectralOptimum A g ∧ ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ,
      Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧
      Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun p A w₀ ε K η) η μ g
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
      Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun p A w₀ ε K η) η μ g :=
  @ref_feedback_recovery_ae m r n A hs w₀ p I ε μ M hε hμ hM hm hn hi good

private axiom ref_jordan_feedback_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8), ∃ g > (0:ℝ),
      SpectralOptimum A g ∧ ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ,
        Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧
        Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun quintic A w₀ ε K η) η μ g
theorem jordan_feedback_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8), ∃ g > (0:ℝ),
      SpectralOptimum A g ∧ ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ,
        Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧
        Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun quintic A w₀ ε K η) η μ g :=
  @ref_jordan_feedback_recovery m r n A hs w₀ ε hε

private axiom ref_prescribed_recovery (Q : Polynomial ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M) (hq : 0 < Q.eval 0)
    (hp : Set.MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Set.Ioc 0 M) (Set.Ioc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0:ℝ) 1)), Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (fun y : ℝ ↦ y*Q.eval (y^2))^[i] s) atTop (𝓝 μ)) :
    PrescribedRecovery (fun s ↦ s*Q.eval (s^2)) ε μ
theorem prescribed_recovery (Q : Polynomial ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M) (hq : 0 < Q.eval 0)
    (hp : Set.MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Set.Ioc 0 M) (Set.Ioc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0:ℝ) 1)), Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (fun y : ℝ ↦ y*Q.eval (y^2))^[i] s) atTop (𝓝 μ)) :
    PrescribedRecovery (fun s ↦ s*Q.eval (s^2)) ε μ :=
  @ref_prescribed_recovery Q I ε μ M hε hμ hM hq hp hn hi good

private axiom ref_jordan_prescribed_recovery {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8), PrescribedRecovery quintic ε μ
theorem jordan_prescribed_recovery {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8), PrescribedRecovery quintic ε μ :=
  @ref_jordan_prescribed_recovery ε hε

private axiom ref_two_example_margins (n : ℕ) :
    let τ : ℝ := 1 - (1/2:ℝ)^n
    let l : ℝ := (1/2:ℝ)^30
    let h : ℝ := 2^10
    SpectralOptimum (trapSample τ l h) (1+(1/2:ℝ)^(n+30)) ∧
      spectralScore (trapSample τ l h) (diagonalMatrix 1 τ) = 1 ∧
      1 < 1+(1/2:ℝ)^(n+30)
theorem two_example_margins (n : ℕ) :
    let τ : ℝ := 1 - (1/2:ℝ)^n
    let l : ℝ := (1/2:ℝ)^30
    let h : ℝ := 2^10
    SpectralOptimum (trapSample τ l h) (1+(1/2:ℝ)^(n+30)) ∧
      spectralScore (trapSample τ l h) (diagonalMatrix 1 τ) = 1 ∧
      1 < 1+(1/2:ℝ)^(n+30) :=
  @ref_two_example_margins n

private axiom ref_bounded_transverse_ratio {x y : ℕ → ℝ} {τ : ℝ} (hx : Tendsto x atTop atTop)
    {C : ℝ} (hy : ∀ᶠ t in atTop, |y t-τ*x t| ≤ C) :
    Tendsto (fun t ↦ y t / x t) atTop (𝓝 τ)
theorem bounded_transverse_ratio {x y : ℕ → ℝ} {τ : ℝ} (hx : Tendsto x atTop atTop)
    {C : ℝ} (hy : ∀ᶠ t in atTop, |y t-τ*x t| ≤ C) :
    Tendsto (fun t ↦ y t / x t) atTop (𝓝 τ) :=
  @ref_bounded_transverse_ratio x y τ hx C hy

private axiom ref_repetition_trajectory {m r n d : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (s : Fin (d+1) → Fin (n+1)) (v : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ)
    (count : ∀ i, ((Finset.univ.filter fun j ↦ s j = i).card : ℝ) / (d+1:ℕ) =
      Real.exp (-inner ℝ (A i) v) / (n+1:ℕ)) (t : ℕ) :
    v + polynomialRun p (A ∘ s) 0 ε K η t = polynomialRun p A v ε K η t
theorem repetition_trajectory {m r n d : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (s : Fin (d+1) → Fin (n+1)) (v : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ)
    (count : ∀ i, ((Finset.univ.filter fun j ↦ s j = i).card : ℝ) / (d+1:ℕ) =
      Real.exp (-inner ℝ (A i) v) / (n+1:ℕ)) (t : ℕ) :
    v + polynomialRun p (A ∘ s) 0 ε K η t = polynomialRun p A v ε K η t :=
  @ref_repetition_trajectory m r n d p A s v ε K η count t

private axiom ref_exceptional_mass_phases (r : ℕ) (D : Set ℝ) (hD : D.Countable) :
    {θ : ℝ | ∃ u : Fin r → ℝ, (∑ i, u i) = 1 ∧
      ∀ i, u i = 0 ∨ Real.exp θ * u i ∈ D}.Countable
theorem exceptional_mass_phases (r : ℕ) (D : Set ℝ) (hD : D.Countable) :
    {θ : ℝ | ∃ u : Fin r → ℝ, (∑ i, u i) = 1 ∧
      ∀ i, u i = 0 ∨ Real.exp θ * u i ∈ D}.Countable :=
  @ref_exceptional_mass_phases r D hD

private axiom ref_four_count_sensitivity (j k : ℕ) :
    ∃ x ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j), ∃ y ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j),
      (86/100:ℝ) ≤ 4^j*x ∧ |x-y| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧
      (1/1000:ℝ) < fourMean quintic (quintic^[j+k] x) -
        fourMean quintic (quintic^[j+k] y)
theorem four_count_sensitivity (j k : ℕ) :
    ∃ x ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j), ∃ y ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j),
      (86/100:ℝ) ≤ 4^j*x ∧ |x-y| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧
      (1/1000:ℝ) < fourMean quintic (quintic^[j+k] x) -
        fourMean quintic (quintic^[j+k] y) :=
  @ref_four_count_sensitivity j k

private axiom ref_compact_escape_criterion {X : Type*} [inst : TopologicalSpace X] {C : Set X}
    (hc : IsCompact C) (y : ℕ → X → ℝ) (hy : ∀ n, Continuous (y n))
    (lo hi : ℝ) (t₀ : ℕ)
    (persist : ∀ x ∈ C, ∀ t ≥ t₀, hi < y t x → ∀ n ≥ t, lo < y n x)
    (late : ∀ T, ∃ n ≥ T, ∃ x ∈ C, y n x ≤ lo) :
    ∃ x ∈ C, ∀ t ≥ t₀, y t x ≤ hi
theorem compact_escape_criterion {X : Type*} [inst : TopologicalSpace X] {C : Set X}
    (hc : IsCompact C) (y : ℕ → X → ℝ) (hy : ∀ n, Continuous (y n))
    (lo hi : ℝ) (t₀ : ℕ)
    (persist : ∀ x ∈ C, ∀ t ≥ t₀, hi < y t x → ∀ n ≥ t, lo < y n x)
    (late : ∀ T, ∃ n ≥ T, ∃ x ∈ C, y n x ≤ lo) :
    ∃ x ∈ C, ∀ t ≥ t₀, y t x ≤ hi :=
  @ref_compact_escape_criterion X inst C hc y hy lo hi t₀ persist late

private axiom ref_repelling_interval_control {z : ℝ} (hz : z ∈ Set.Icc (85/100:ℝ) (89/100))
    (fix : quintic z = z) (j k : ℕ) :
    ∃ q ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j), quintic^[j] q = z ∧ z ≤ 4^j*q ∧
      ∀ v ∈ Set.Icc (687/1000:ℝ) (1110/1000), ∃ y ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j),
        |y-q| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧ quintic^[j+k+6] y = v
theorem repelling_interval_control {z : ℝ} (hz : z ∈ Set.Icc (85/100:ℝ) (89/100))
    (fix : quintic z = z) (j k : ℕ) :
    ∃ q ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j), quintic^[j] q = z ∧ z ≤ 4^j*q ∧
      ∀ v ∈ Set.Icc (687/1000:ℝ) (1110/1000), ∃ y ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j),
        |y-q| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧ quintic^[j+k+6] y = v :=
  @ref_repelling_interval_control z hz fix j k

private axiom ref_one_step_predecessor {f : ℝ → ℝ} {a b target d : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (move : |f a - a| ≤ d) (left : a+d ≤ target) (right : target ≤ f b) :
    ∃ u ∈ Set.Icc a b, f u = target
theorem one_step_predecessor {f : ℝ → ℝ} {a b target d : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (move : |f a - a| ≤ d) (left : a+d ≤ target) (right : target ≤ f b) :
    ∃ u ∈ Set.Icc a b, f u = target :=
  @ref_one_step_predecessor f a b target d hab hf move left right

private axiom ref_common_initial_state {X Y : Type*} [instX : TopologicalSpace X] [instY : TopologicalSpace Y]
    {C : Set X} (hc : IsCompact C) (run : ℕ → X → Y)
    (hcont : ∀ t, Continuous (run t)) (allowed : ℕ → Set Y)
    (hclosed : ∀ t, IsClosed (allowed t))
    (finite : ∀ T : ℕ, ∃ x ∈ C, ∀ t ≤ T, run t x ∈ allowed t) :
    ∃ x ∈ C, ∀ t, run t x ∈ allowed t
theorem common_initial_state {X Y : Type*} [instX : TopologicalSpace X] [instY : TopologicalSpace Y]
    {C : Set X} (hc : IsCompact C) (run : ℕ → X → Y)
    (hcont : ∀ t, Continuous (run t)) (allowed : ℕ → Set Y)
    (hclosed : ∀ t, IsClosed (allowed t))
    (finite : ∀ T : ℕ, ∃ x ∈ C, ∀ t ≤ T, run t x ∈ allowed t) :
    ∃ x ∈ C, ∀ t, run t x ∈ allowed t :=
  @ref_common_initial_state X Y instX instY C hc run hcont allowed hclosed finite

private axiom ref_pointwise_tail_menu {X : Type*} [xtop : TopologicalSpace X] [xt2 : T2Space X] [xc : CompactSpace X]
    [xn : Nonempty X] (e : ℕ → ContinuousMap X ℝ) (B : ℝ) (bound : ∀ k x, |e k x| ≤ B)
    (conv : ∀ x, Tendsto (fun k => e k x) atTop (𝓝 0)) (b : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ F : Finset ℕ, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x, (∑ i, w i * e (b+i.val) x) < δ
theorem pointwise_tail_menu {X : Type*} [xtop : TopologicalSpace X] [xt2 : T2Space X] [xc : CompactSpace X]
    [xn : Nonempty X] (e : ℕ → ContinuousMap X ℝ) (B : ℝ) (bound : ∀ k x, |e k x| ≤ B)
    (conv : ∀ x, Tendsto (fun k => e k x) atTop (𝓝 0)) (b : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ F : Finset ℕ, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x, (∑ i, w i * e (b+i.val) x) < δ :=
  @ref_pointwise_tail_menu X xtop xt2 xc xn e B bound conv b δ pos

private axiom ref_residue_drift {ι : Type*} [inst : Fintype ι] (τ : Equiv.Perm ι) (g : ι → ℝ)
    (pos : ∀ i, 0 < g i) (period : ∀ i, g (τ (τ i)) = g i)
    (diff : ∃ i, g (τ i) ≠ g i) (c : ℝ) (hc : 1 < c) :
    (2 * ∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) =
      (1-c) * ∑ i, (g (τ i)-g i)^2/((g i+c*g (τ i))*(g (τ i)+c*g i)) ∧
    (∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) < 0
theorem residue_drift {ι : Type*} [inst : Fintype ι] (τ : Equiv.Perm ι) (g : ι → ℝ)
    (pos : ∀ i, 0 < g i) (period : ∀ i, g (τ (τ i)) = g i)
    (diff : ∃ i, g (τ i) ≠ g i) (c : ℝ) (hc : 1 < c) :
    (2 * ∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) =
      (1-c) * ∑ i, (g (τ i)-g i)^2/((g i+c*g (τ i))*(g (τ i)+c*g i)) ∧
    (∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) < 0 :=
  @ref_residue_drift ι inst τ g pos period diff c hc

-- Share the four statements between the reference axioms and the challenge targets.
-- The statements use quantifiers inside local notation; Lean elaborates them at each use.
set_option quotPrecheck false
local notation "challengeSpatialCycleWeights" =>
    ∃ m : Fin 4 → ℕ, (∀ r, 0 < m r) ∧
      ∀ (g : Fin 4 → ℝ) (τ : Equiv.Perm (Fin 4)),
        (∑ r, (m r : ℝ) * slope ^ r.val * g (τ r)) /
          (∑ r, (m r : ℝ) * slope ^ r.val) = (∑ r, g r) / 4
private axiom ref_spatial_cycle_weights : challengeSpatialCycleWeights
theorem spatial_cycle_weights : challengeSpatialCycleWeights := @ref_spatial_cycle_weights

local notation "challengePhaseAccess" => ∀ {X : Type*} [inst : TopologicalSpace X] (p : X → X) (hp : Continuous p)
    (v : ℕ → X) {z ξ : X} (back : ∀ j, p (v (j+1)) = v j) (hz : Tendsto v atTop (𝓝 z))
    (h : ℕ) (hh : 0 < h) (cycle : Tendsto (fun n ↦ p^[h*n] (v 0)) atTop (𝓝 ξ))
    (U : Set X) (hU : U ∈ 𝓝 z) (r : ℕ) (hr : r < h),
    ∃ u ∈ U, Tendsto (fun n ↦ p^[h*n] u) atTop (𝓝 (p^[r] ξ))
private axiom ref_phase_access : challengePhaseAccess
theorem phase_access : challengePhaseAccess := @ref_phase_access

local notation "challengeAccumulatedMatrixRate" => ∀ {K : ℕ → ℕ} {η : ℕ → ℝ} {ε H : ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (bound : ∀ᶠ t in atTop, slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t) ≤ H),
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 ↦ diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ 2*(12*Real.exp 1*H/α)^2
private axiom ref_accumulated_matrix_rate : challengeAccumulatedMatrixRate
theorem accumulated_matrix_rate : challengeAccumulatedMatrixRate := @ref_accumulated_matrix_rate

local notation "challengeAccumulatedMatrixLimit" => ∀ {K : ℕ → ℕ} {η : ℕ → ℝ} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (small : Tendsto (fun t ↦ slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t))
      atTop (𝓝 0)),
    Tendsto (fun t ↦
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 ↦ diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 (5/6))
private axiom ref_accumulated_matrix_limit : challengeAccumulatedMatrixLimit
theorem accumulated_matrix_limit : challengeAccumulatedMatrixLimit := @ref_accumulated_matrix_limit

end MuonMargin.Palomar
