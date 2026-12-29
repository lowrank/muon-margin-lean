module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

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

end MuonMargin
