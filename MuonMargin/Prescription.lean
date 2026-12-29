module

public import MuonMargin.Model
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # A common distribution on positive outer step schedules -/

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
