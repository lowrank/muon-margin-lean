module

public import MuonMargin

public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin.Palomar

/-- Uniform Taylor, linear and invariant-interval bounds for every quintic iterate. -/
theorem response_bounds (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ response k s ∧ response k s ≤ 5/4 ∧ response k s ≤ slope^k*s ∧
      slope^k*s-(slope^k*s)^3 ≤ response k s :=
  MuonMargin.response_bounds k hs hs'

/-- Positive response once the amplified singular input reaches a small threshold. -/
theorem response_threshold (k : ℕ) {s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hx : b ≤ slope^k*s) : b/2 ≤ response k s :=
  MuonMargin.response_threshold k hs hs' hb hb' hx

/-- Equivalence used to pass from unit intervals to the linear count-growth condition, in the nontrivial direction. -/
theorem boundedRise_of_unit {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hsmall : ∀ᶠ t in atTop, η t ≤ 1/2) (hu : BoundedUnitRise K η) :
    ∃ D v : ℝ, 0 ≤ D ∧ 0 < v ∧ BoundedRise K η D v :=
  MuonMargin.boundedRise_of_unit hη hsmall hu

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
  MuonMargin.log_barrier hD hv hη hinfty hgrowth hsmall hrise hdrop

/-- Divergence of the leading parameter entry on the actual two-by-two diagonal trajectory. -/
theorem first_entry_diverges {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (K : ℕ → ℕ) {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t)
    (hinfty : Tendsto (elapsed η) atTop atTop) :
    Tendsto (fun t => (diagRun α ε K η t).1) atTop atTop :=
  MuonMargin.first_entry_diverges hα hε K hη hinfty

/-- The quadratic large-scale estimate about five sixths in the spectral-margin obstruction corollary. -/
theorem diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hzero : Tendsto η atTop (𝓝 0)) (hinfty : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |marginFraction (diagRun α ε K η t)-5/6| ≤ C/α^2 :=
  MuonMargin.diagonal_rate hD hv hε hη hzero hinfty hg

/-- Failure of universal recovery whenever the inner count has bounded rises during unit intervals of outer time. -/
theorem unit_rise_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hzero : Tendsto η atTop (𝓝 0))
    (hinfty : Tendsto (elapsed η) atTop atTop) (hunit : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t => marginFraction (diagRun α ε K η t)) atTop (𝓝 1) :=
  MuonMargin.unit_rise_obstruction hε hη hzero hinfty hunit

end MuonMargin.Palomar
