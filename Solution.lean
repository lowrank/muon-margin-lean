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

theorem quintic_cubic_estimate {a b c M s : ℝ} (ha : 1 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : Set.MapsTo (polynomialQuintic a b c) (Set.Icc 0 M) (Set.Icc 0 M))
    (hbc : c * M ^ 2 ≤ b) (hs : s ∈ Set.Icc 0 M) (k : ℕ) :
    let d := (polynomialQuintic a b c)^[k] s
    0 ≤ d ∧ d ≤ M ∧ d ≤ a ^ k * s ∧
      a ^ k * s - d ≤ cubicConstant a b * ((a ^ k) ^ 3 - a ^ k) * s ^ 3 :=
  @MuonMargin.quintic_cubic_estimate a b c M s ha hb hc hM hbc hs k

theorem quintic_cubic_optimal {a b c C : ℝ} (ha : 1 < a)
    (h : ∀ k : ℕ, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      a ^ k * s - (polynomialQuintic a b c)^[k] s ≤ C * (a ^ k * s)^3) :
    cubicConstant a b ≤ C :=
  @MuonMargin.quintic_cubic_optimal a b c C ha h

theorem jordan_iterate (k : ℕ) (s : ℝ) :
    (polynomialQuintic slope (191 / 40) (4063 / 2000))^[k] s = response k s :=
  @MuonMargin.jordan_iterate k s

theorem fixed_scalar {p : ℝ → ℝ} (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    {a b : ℝ} (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s*(1-p^[k] s) ≤ q^k :=
  @MuonMargin.fixed_scalar p hp hm h₀ h₁ hi a b ha hb ha' hb'

theorem newton_comparison {p : ℝ → ℝ}
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1)
    (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : s*(1-p^[k] s) ≤ (2/3 : ℝ)^k :=
  @MuonMargin.newton_comparison p hc k s hs

theorem polynomialRun_jordan {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (w₀ : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ) (t : ℕ) :
    polynomialRun (polynomialQuintic slope (191/40) (4063/2000)) A w₀ ε K η t =
      run (matrixComponents m r) A w₀ 1 ε K η t :=
  @MuonMargin.polynomialRun_jordan m r n A w₀ ε K η t

theorem fixed_point_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h a b : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hp : ContinuousOn p (Set.Icc 0 1))
    (hm : Set.MapsTo p (Set.Icc 0 1) (Set.Icc 0 1)) (h₀ : p 0 = 0) (h₁ : p 1 = 1)
    (hi : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s < p s)
    (ha : HasDerivAt p a 0) (hb : HasDerivAt p b 1) (ha' : 1 < a) (hb' : b < 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε fixedCount (harmonicStep h)) (harmonicStep h) 1 g :=
  @MuonMargin.fixed_point_recovery m r n p A hs w₀ ε h a b hε hh hp hm h₀ h₁ hi ha hb ha' hb'

theorem newton_comparison_recovery {m r n : ℕ} {p : ℝ → ℝ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1)
    (hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, newtonSchulz s ≤ p s ∧ p s ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun p A w₀ ε cubicCount (harmonicStep h)) (harmonicStep h) 1 g :=
  @MuonMargin.newton_comparison_recovery m r n p A hs w₀ ε h hε hh hr hc

theorem newton_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε h : ℝ}
    (hε : 0 < ε) (hh : 0 < h) (hr : h*nuclearRadius A ≤ 1) :
    ∃ g > (0 : ℝ), SpectralOptimum A g ∧
      RecoveryRate A (polynomialRun newtonSchulz A w₀ ε cubicCount (harmonicStep h))
        (harmonicStep h) 1 g :=
  @MuonMargin.newton_recovery m r n A hs w₀ ε h hε hh hr

theorem four_phase_mean {p : ℝ → ℝ} (hp : Continuous p) {s ξ : ℝ}
    (hξ : p^[4] ξ = ξ) (h : Tendsto (fun t : ℕ ↦ p^[4*t] s) atTop (𝓝 ξ)) (i : ℕ) :
    Tendsto (fun t : ℕ ↦ fourMean p (p^[4*t+i] s)) atTop (𝓝 (fourMean p ξ)) :=
  @MuonMargin.four_phase_mean p hp s ξ hξ h i

theorem four_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 →
      Tendsto (fun k : ℕ ↦ fourMean p (p^[4*k] (a*‖rightPart z j‖))) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ (4:ℝ)⁻¹ • ∑ i ∈ Finset.range 4,
      spectralMap (fun s ↦ p^[4*k+i] (a*s)) z) atTop (𝓝 (μ • compactPolar z)) :=
  @MuonMargin.four_average_polar m r z p a μ h

theorem jordan_four_cycle :
    ∃ ξ ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000),
      quintic^[4] ξ = ξ ∧ quintic ξ ≠ ξ ∧ quintic^[2] ξ ≠ ξ ∧
      fourMean quintic ξ ∈ Set.Ioo (903/1000:ℝ) (905/1000) ∧
      ∀ s ∈ Set.Icc (75281621/100000000:ℝ) (75301621/100000000), ∀ i : ℕ,
        Tendsto (fun k : ℕ ↦ fourMean quintic (quintic^[4*k+i] s)) atTop (𝓝 (fourMean quintic ξ)) :=
  @MuonMargin.jordan_four_cycle

theorem orbit_average_polar {m r : ℕ} (z : FMatrix m r) (p : ℝ → ℝ)
    (I : ℕ → Finset ℕ) {a μ : ℝ}
    (h : ∀ j : Fin r, ‖rightPart z j‖ ≠ 0 → Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, p^[i] (a*‖rightPart z j‖)) atTop (𝓝 μ)) :
    Tendsto (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ • ∑ i ∈ I k,
      spectralMap (fun s ↦ p^[i] (a*s)) z) atTop (𝓝 (μ • compactPolar z)) :=
  @MuonMargin.orbit_average_polar m r z p I a μ h

theorem exists_balanced_count {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Finset ℕ} (hI : I.Nonempty) (v : ℕ → E) (z u : E) (q : ℝ) :
    let D := (I.card : ℝ)⁻¹ • ∑ i ∈ I, v i
    ∃ i ∈ I, inner ℝ z (v i-D) + q*inner ℝ u (v i-D) ≤ 0 :=
  @MuonMargin.exists_balanced_count E _ _ I hI v z u q

theorem feedback_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z v : ℕ → E} {q c η : ℕ → ℝ} {B C : ℝ}
    (hZ : Z 0 = 0) (hq : q 0 = 0) (hη : ∀ t, 0 ≤ η t)
    (zstep : ∀ t, Z (t+1) = Z t + η t • v t) (qstep : ∀ t, q (t+1) = q t + η t*c t)
    (choice : ∀ t, inner ℝ (Z t) (v t) + q t*c t ≤ 0)
    (hv : ∀ t, ‖v t‖^2 + (c t)^2 ≤ B) (hB : 0 ≤ B)
    (budget : ∀ t, ∑ i ∈ Finset.range t, (η i)^2 ≤ C) :
    ∀ t, ‖Z t‖^2 + (q t)^2 ≤ B*C :=
  @MuonMargin.feedback_energy E _ _ Z v q c η B C hZ hq hη zstep qstep choice hv hB budget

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
  @MuonMargin.feedback_recovery_everywhere m r n A hs w₀ p I ε μ M hε hμ hM hm hn hi good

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
  MuonMargin.jordan_three_limiting_means

open MeasureTheory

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
  @MuonMargin.feedback_recovery_ae m r n A hs w₀ p I ε μ M hε hμ hM hm hn hi good

theorem jordan_feedback_recovery {m r n : ℕ} (A : Fin (n+1) → FMatrix m r)
    (hs : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m r) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8), ∃ g > (0:ℝ),
      SpectralOptimum A g ∧ ∃ K : ℕ → ℕ, ∃ η : ℕ → ℝ,
        Tendsto K atTop atTop ∧ (∀ t, 0 < η t) ∧ Tendsto η atTop (𝓝 0) ∧
        Tendsto (elapsed η) atTop atTop ∧ RecoveryRate A (polynomialRun quintic A w₀ ε K η) η μ g :=
  @MuonMargin.jordan_feedback_recovery m r n A hs w₀ ε hε

theorem prescribed_recovery (Q : Polynomial ℝ) (I : ℕ → Finset ℕ) {ε μ M : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hM : 1 ≤ M) (hq : 0 < Q.eval 0)
    (hp : Set.MapsTo (fun s : ℝ ↦ s*Q.eval (s^2)) (Set.Ioc 0 M) (Set.Ioc 0 M))
    (hn : ∀ k, (I k).Nonempty) (hi : ∀ k, ∀ i ∈ I k, k ≤ i)
    (good : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0:ℝ) 1)), Tendsto
      (fun k : ℕ ↦ ((I k).card : ℝ)⁻¹ * ∑ i ∈ I k, (fun y : ℝ ↦ y*Q.eval (y^2))^[i] s) atTop (𝓝 μ)) :
    PrescribedRecovery (fun s ↦ s*Q.eval (s^2)) ε μ :=
  @MuonMargin.prescribed_recovery Q I ε μ M hε hμ hM hq hp hn hi good

theorem jordan_prescribed_recovery {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ Set.Icc (90400254/10^8:ℝ) (90400257/10^8), PrescribedRecovery quintic ε μ :=
  @MuonMargin.jordan_prescribed_recovery ε hε

theorem two_example_margins (n : ℕ) :
    let τ : ℝ := 1 - (1/2:ℝ)^n
    let l : ℝ := (1/2:ℝ)^30
    let h : ℝ := 2^10
    SpectralOptimum (trapSample τ l h) (1+(1/2:ℝ)^(n+30)) ∧
      spectralScore (trapSample τ l h) (diagonalMatrix 1 τ) = 1 ∧
      1 < 1+(1/2:ℝ)^(n+30) :=
  @MuonMargin.trap_rational_margins n

theorem bounded_transverse_ratio {x y : ℕ → ℝ} {τ : ℝ} (hx : Tendsto x atTop atTop)
    {C : ℝ} (hy : ∀ᶠ t in atTop, |y t-τ*x t| ≤ C) :
    Tendsto (fun t ↦ y t / x t) atTop (𝓝 τ) :=
  @MuonMargin.trap_coordinate_ratio x y τ hx C hy

theorem repetition_trajectory {m r n d : ℕ} (p : ℝ → ℝ) (A : Fin (n+1) → FMatrix m r)
    (s : Fin (d+1) → Fin (n+1)) (v : FMatrix m r) (ε : ℝ) (K : ℕ → ℕ) (η : ℕ → ℝ)
    (count : ∀ i, ((Finset.univ.filter fun j ↦ s j = i).card : ℝ) / (d+1:ℕ) =
      Real.exp (-inner ℝ (A i) v) / (n+1:ℕ)) (t : ℕ) :
    v + polynomialRun p (A ∘ s) 0 ε K η t = polynomialRun p A v ε K η t :=
  @MuonMargin.polynomialRun_repeat m r n d p A s v ε K η count t

theorem exceptional_mass_phases (r : ℕ) (D : Set ℝ) (hD : D.Countable) :
    {θ : ℝ | ∃ u : Fin r → ℝ, (∑ i, u i) = 1 ∧
      ∀ i, u i = 0 ∨ Real.exp θ * u i ∈ D}.Countable :=
  @MuonMargin.countable_mass_phases r D hD

theorem four_count_sensitivity (j k : ℕ) :
    ∃ x ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j), ∃ y ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j),
      (86/100:ℝ) ≤ 4^j*x ∧ |x-y| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧
      (1/1000:ℝ) < fourMean quintic (quintic^[j+k] x) -
        fourMean quintic (quintic^[j+k] y) :=
  @MuonMargin.jordan_four_response_sensitivity j k

theorem compact_escape_criterion {X : Type*} [inst : TopologicalSpace X] {C : Set X}
    (hc : IsCompact C) (y : ℕ → X → ℝ) (hy : ∀ n, Continuous (y n))
    (lo hi : ℝ) (t₀ : ℕ)
    (persist : ∀ x ∈ C, ∀ t ≥ t₀, hi < y t x → ∀ n ≥ t, lo < y n x)
    (late : ∀ T, ∃ n ≥ T, ∃ x ∈ C, y n x ≤ lo) :
    ∃ x ∈ C, ∀ t ≥ t₀, y t x ≤ hi :=
  @MuonMargin.compact_escape_test X inst C hc y hy lo hi t₀ persist late

theorem repelling_interval_control {z : ℝ} (hz : z ∈ Set.Icc (85/100:ℝ) (89/100))
    (fix : quintic z = z) (j k : ℕ) :
    ∃ q ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j), quintic^[j] q = z ∧ z ≤ 4^j*q ∧
      ∀ v ∈ Set.Icc (687/1000:ℝ) (1110/1000), ∃ y ∈ Set.Ioc (0:ℝ) ((2/3:ℝ)^j),
        |y-q| ≤ (2/3:ℝ)^j*(1000/1001:ℝ)^k ∧ quintic^[j+k+6] y = v :=
  @MuonMargin.jordan_interval_control z hz fix j k

theorem one_step_predecessor {f : ℝ → ℝ} {a b target d : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (move : |f a - a| ≤ d) (left : a+d ≤ target) (right : target ≤ f b) :
    ∃ u ∈ Set.Icc a b, f u = target :=
  @MuonMargin.predecessor_in_interval f a b target d hab hf move left right

theorem common_initial_state {X Y : Type*} [instX : TopologicalSpace X] [instY : TopologicalSpace Y]
    {C : Set X} (hc : IsCompact C) (run : ℕ → X → Y)
    (hcont : ∀ t, Continuous (run t)) (allowed : ℕ → Set Y)
    (hclosed : ∀ t, IsClosed (allowed t))
    (finite : ∀ T : ℕ, ∃ x ∈ C, ∀ t ≤ T, run t x ∈ allowed t) :
    ∃ x ∈ C, ∀ t, run t x ∈ allowed t :=
  @MuonMargin.common_initial_state X Y instX instY C hc run hcont allowed hclosed finite

theorem pointwise_tail_menu {X : Type*} [xtop : TopologicalSpace X] [xt2 : T2Space X] [xc : CompactSpace X]
    [xn : Nonempty X] (e : ℕ → ContinuousMap X ℝ) (B : ℝ) (bound : ∀ k x, |e k x| ≤ B)
    (conv : ∀ x, Tendsto (fun k => e k x) atTop (𝓝 0)) (b : ℕ) {δ : ℝ} (pos : 0 < δ) :
    ∃ F : Finset ℕ, ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x, (∑ i, w i * e (b+i.val) x) < δ :=
  @MuonMargin.pointwise_tail_menu X xtop xt2 xc xn e B bound conv b δ pos

theorem residue_drift {ι : Type*} [inst : Fintype ι] (τ : Equiv.Perm ι) (g : ι → ℝ)
    (pos : ∀ i, 0 < g i) (period : ∀ i, g (τ (τ i)) = g i)
    (diff : ∃ i, g (τ i) ≠ g i) (c : ℝ) (hc : 1 < c) :
    (2 * ∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) =
      (1-c) * ∑ i, (g (τ i)-g i)^2/((g i+c*g (τ i))*(g (τ i)+c*g i)) ∧
    (∑ i, (g (τ i)-g i)/(g i+c*g (τ i))) < 0 :=
  @MuonMargin.residue_drift ι inst τ g pos period diff c hc

theorem spatial_cycle_weights :
    ∃ m : Fin 4 → ℕ, (∀ r, 0 < m r) ∧
      ∀ (g : Fin 4 → ℝ) (τ : Equiv.Perm (Fin 4)),
        (∑ r, (m r : ℝ) * slope ^ r.val * g (τ r)) /
          (∑ r, (m r : ℝ) * slope ^ r.val) = (∑ r, g r) / 4 :=
  MuonMargin.spatial_cycle_weights

theorem phase_access {X : Type*} [inst : TopologicalSpace X] (p : X → X) (hp : Continuous p)
    (v : ℕ → X) {z ξ : X} (back : ∀ j, p (v (j+1)) = v j) (hz : Tendsto v atTop (𝓝 z))
    (h : ℕ) (hh : 0 < h) (cycle : Tendsto (fun n ↦ p^[h*n] (v 0)) atTop (𝓝 ξ))
    (U : Set X) (hU : U ∈ 𝓝 z) (r : ℕ) (hr : r < h) :
    ∃ u ∈ U, Tendsto (fun n ↦ p^[h*n] u) atTop (𝓝 (p^[r] ξ)) :=
  @MuonMargin.phase_access X inst p hp v z ξ back hz h hh cycle U hU r hr

theorem accumulated_matrix_rate {K : ℕ → ℕ} {η : ℕ → ℝ} {ε H : ℝ}
    (hε : 0 < ε) (hH : 0 < H) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (bound : ∀ᶠ t in atTop, slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t) ≤ H) :
    ∀ᶠ α : ℝ in atTop, ∀ᶠ t in atTop,
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 ↦ diagonalMatrix 2 1) 0 α ε K η t
      |inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)-5/6| ≤ 2*(12*Real.exp 1*H/α)^2 :=
  @MuonMargin.accumulated_matrix_rate K η ε H hε hH hη hz hin bound

theorem accumulated_matrix_limit {K : ℕ → ℕ} {η : ℕ → ℝ} {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop)
    (small : Tendsto (fun t ↦ slope^(K t)/(1+elapsed (fun j ↦ η j*slope^(K j)) t))
      atTop (𝓝 0)) :
    Tendsto (fun t ↦
      let w := run (matrixComponents 2 2) (fun _ : Fin 1 ↦ diagonalMatrix 2 1) 0 α ε K η t
      inner ℝ (diagonalMatrix 2 1) w/(3*opNorm w)) atTop (𝓝 (5/6)) :=
  @MuonMargin.accumulated_matrix_limit K η α ε hα hε hη hz hin small
theorem matrix_loss_any_counts {m n r : ℕ} (A : Fin (n+1) → FMatrix m (r+1))
    (sep : ∃ v, ∀ i, 0 < inner ℝ (A i) v) (w₀ : FMatrix m (r+1))
    {α ε : ℝ} (hα : 0 < α) (he : 0 < ε) (K : ℕ → ℕ) {η : ℕ → ℝ}
    (hη : ∀ t, 0 ≤ η t) (hz : Tendsto η atTop (𝓝 0))
    (hin : Tendsto (elapsed η) atTop atTop) :
    Tendsto (fun t ↦ loss A α (run (matrixComponents m (r+1)) A w₀ α ε K η t)) atTop (𝓝 0) :=
  @MuonMargin.matrix_loss_any_counts m n r A sep w₀ α ε hα he K η hη hz hin

end MuonMargin.Palomar
