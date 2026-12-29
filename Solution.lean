module

public import MuonMargin

public section
open Filter
open scoped Topology BigOperators
namespace MuonMargin.Palomar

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
  MuonMargin.matrix_dilation A hsep w₀ he hD hv hη hz hin hg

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
  MuonMargin.matrix_slow A hsep w₀ hα he hD hη hz hin hg

/-- The two-scale limit of the actual spectral margin for each fixed finite sample. -/
theorem spectral_dilation {m r n : ℕ} {A : Fin (n+1) → FMatrix m (r+1)} {u : FMatrix m (r+1)}
    {g : ℝ} (h : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {ε D v : ℝ} (he : 0 < ε) (hD : 0 ≤ D) (hv : 0 < v)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : BoundedRise K η D v)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      |spectralScore A (run (matrixComponents m (r+1)) A w₀ α ε K η t)-g/opNorm u| < b :=
  MuonMargin.spectral_dilation h w₀ he hD hv hη hz hin hg hb

/-- The sharp dimension-dependent lower bound on the selected fraction, for every signed sample and every operator-unit competitor. -/
theorem dimension_ratio {m r n : ℕ} {A : Fin (n+1) → FMatrix m r} {u : FMatrix m r} {g : ℝ}
    (h : MaxMargin A u g) (w : FMatrix m r) (hw : opNorm w ≤ 1) :
    (2/(1+Real.sqrt (min m r)))*minScore A w ≤ g/opNorm u :=
  MuonMargin.dimension_ratio h w hw

/-- Optimality of the identity on the full operator-norm unit ball for the extremal single-matrix sample. -/
theorem axis_optimum (q : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (∀ w : FMatrix (q+1) (q+1), opNorm w ≤ 1 → inner ℝ (axisMatrix q a) w ≤ a+q) ∧
    opNorm (axisMatrix q 1)=1 ∧ inner ℝ (axisMatrix q a) (axisMatrix q 1)=a+q :=
  MuonMargin.axis_optimum q ha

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
  MuonMargin.extremal_margin_fraction q he hD hv hη hz hin hg hb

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
  MuonMargin.arbitrarily_small_fraction he hD hv hη hz hin hg hb

/-- The limiting margin in the operator norm in the slow-rise part of the main theorem. -/
theorem slow_spectral_margin {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    {u : FMatrix m (r+1)} {g : ℝ} (hm : MaxMargin A u g) (w₀ : FMatrix m (r+1))
    {α ε D : ℝ} (hα : 0 < α) (he : 0 < ε) (hD : 0 ≤ D)
    {K : ℕ → ℕ} {η : ℕ → ℝ} (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hg : ∀ v > (0:ℝ), BoundedRise K η D v) :
    let w := run (matrixComponents m (r+1)) A w₀ α ε K η
    Tendsto (fun t => spectralScore A (w t)) atTop (𝓝 (g/opNorm u)) :=
  MuonMargin.slow_spectral_margin A hm w₀ hα he hD hη hz hin hg

/-- A bounded unit-interval rise precludes universal spectral recovery for the full rectangular-matrix Muon algorithm. -/
theorem true_matrix_obstruction {K : ℕ → ℕ} {η : ℕ → ℝ} {ε : ℝ}
    (he : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) (hu : BoundedUnitRise K η) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1) :=
  MuonMargin.true_matrix_obstruction he hη hz hin hu

/-- The uniform quadratic large-scale estimate about five sixths for the actual full matrix iterates on the diagonal sample. -/
theorem matrix_diagonal_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {D v ε : ℝ}
    (hD : 0 ≤ D) (hv : 0 < v) (he : 0 < ε) (hη : ∀ t, 0 ≤ η t)
    (hz : Tendsto η atTop (𝓝 0)) (hin : Tendsto (elapsed η) atTop atTop)
    (hg : BoundedRise K η D v) :
    ∃ C > (0:ℝ), ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ C/α^2 :=
  MuonMargin.matrix_diagonal_rate hD hv he hη hz hin hg

/-- The spectral optimum of three on the example, over the full operator-norm unit ball. -/
theorem diagonal_optimum :
    (∀ w : FMatrix 2 2, opNorm w ≤ 1 → inner ℝ (diagonalMatrix 2 1) w ≤ 3) ∧
    opNorm (diagonalMatrix 1 1)=1 ∧ inner ℝ (diagonalMatrix 2 1) (diagonalMatrix 1 1)=3 :=
  MuonMargin.diagonal_optimum

/-- The two diagonal entry recurrences exactly reproduce the singular-value update at every training iteration. -/
theorem diagonal_trajectory (α ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε K η t =
      diagonalMatrix (diagRun α ε K η t).1 (diagRun α ε K η t).2 :=
  MuonMargin.diagonal_trajectory α ε K η t

/-- A rescaling defeats every fixed coefficient pair in the logarithmic-count and harmonic-step schedule. -/
theorem logarithmic_obstruction {a c ε : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ α > (0:ℝ), ¬ Tendsto (fun t =>
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 => diagonalMatrix 2 1) 0 α ε
        (fun j : ℕ => ⌈c*Real.log ((j:ℝ)+2)⌉₊) (fun j : ℕ => a/((j:ℝ)+1)) t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 1) :=
  MuonMargin.logarithmic_obstruction ha hc he

/-- The growing square-root-logarithmic schedule satisfies the slow-rise hypothesis with a common additive allowance. -/
theorem sqrt_log_counts {a : ℝ} (ha : 0 < a) (v : ℝ) (hv : 0 < v) :
    BoundedRise (fun t : ℕ => ⌈Real.sqrt (Real.log ((t:ℝ)+2))⌉₊)
      (fun t : ℕ => a/((t:ℝ)+1)) (Real.log slope) v :=
  MuonMargin.sqrt_log_counts ha v hv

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

end MuonMargin.Palomar
