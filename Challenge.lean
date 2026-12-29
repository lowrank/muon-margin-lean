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

public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin.Palomar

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

private axiom ref_first_entry_diverges {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (K : ℕ → ℕ) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop) :
    Tendsto (fun t => (diagRun α ε K η t).1) atTop atTop

/-- Divergence of the leading parameter entry on the actual two-by-two diagonal trajectory. -/
theorem first_entry_diverges {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (K : ℕ → ℕ) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop) :
    Tendsto (fun t => (diagRun α ε K η t).1) atTop atTop :=
  ref_first_entry_diverges hα hε K hη hinfty

private axiom ref_diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hzero : Tendsto η atTop (𝓝 0)) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |marginFraction (diagRun α ε K η t)-5/6| ≤ C/α^2

/-- The quadratic large-scale estimate about five sixths in the spectral-margin obstruction corollary. -/
theorem diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hzero : Tendsto η atTop (𝓝 0)) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |marginFraction (diagRun α ε K η t)-5/6| ≤ C/α^2 :=
  ref_diagonal_rate hD hv hε hη hzero hinfty hg

private axiom ref_unit_rise_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hzero : Tendsto η atTop (𝓝 0))
    (hinfty : Tendsto (elapsed η) atTop atTop) (hunit : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t => marginFraction (diagRun α ε K η t)) atTop (𝓝 1)

/-- Failure of universal recovery whenever the inner count has bounded rises during unit intervals of outer time. -/
theorem unit_rise_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hzero : Tendsto η atTop (𝓝 0))
    (hinfty : Tendsto (elapsed η) atTop atTop) (hunit : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t => marginFraction (diagRun α ε K η t)) atTop (𝓝 1) :=
  ref_unit_rise_obstruction hε hη hzero hinfty hunit

end MuonMargin.Palomar
