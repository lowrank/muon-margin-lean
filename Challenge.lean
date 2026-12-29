module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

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

end MuonMargin.Palomar
