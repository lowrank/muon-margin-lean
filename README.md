# Margin selection for polynomial Muon updates

The Lean 4.35 development follows the matrix trajectory in the accompanying paper. The signed examples can be any finite strictly separable sample of real rectangular matrices. The loss is exponential, momentum is zero, and the stabilizer is fixed and positive.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Bibliography](paper/paper.bib)

To rebuild the manuscript, run `latexmk -pdf -outdir=build paper.tex` from `paper/`.

## Spectral-margin recovery

The fixed-point theorem proves both rates on the actual training iterates. With $S_T$ the accumulated outer step size, the negative log loss differs from $\gamma_{\rm op}S_T$ by a bounded amount, and the normalized margin differs from the optimum by $O(1/S_T)$. The theorem uses the paper’s squared-logarithmic inner count. For Newton–Schulz and every polynomial above the cubic and bounded by one on the unit interval, the smaller logarithmic count suffices when the harmonic step coefficient times the maximum nuclear norm of an example is at most one. [Recovery theorems](MuonMargin/RecoverySchedules.lean) · [Matrix recurrence](MuonMargin/PolynomialTraining.lean)

For the general quintic with coefficients $a,b,c$, Lean gives the finite-count cubic error and proves that $b/[a(a^2-1)]$ is the smallest uniform constant under the invariant-interval hypotheses. The four-count matrix average at a fixed gradient converges whenever the scalar averages converge at its positive singular inputs. [Sharp cubic bound](MuonMargin/Polynomial.lean) · [Four-count averages](MuonMargin/FourCycle.lean)

For arbitrary finite sets of inner counts, if their scalar response means converge to the same positive value $\mu$ at **every** input in $(0,1)$, Lean constructs counts on the evolving gradient. The outer steps are harmonic. The negative log loss is $\mu\gamma_{\rm op}S_T+O(1)$, and the margin error is $O(1/S_T)$ on every finite separable sample. A single choice of count balances the matrix displacement and the score error. [Feedback recovery](MuonMargin/Feedback.lean) · [Finite count averages](MuonMargin/OrbitMeans.lean)

The paper also gives one deterministic pair of schedules for all real samples when the scalar means agree at every positive input. Lean verifies the uniform finite convex approximation used to choose the counts. The realization along the moving trajectory is proved in the paper. Its two-cycle corollary exhibits an oscillating quintic for which both schedules can be fixed in advance. [Finite mixture](MuonMargin/PointwiseMenu.lean)

For Jordan’s quintic, Lean classifies the limit of the mean of four consecutive iterates for every $s\in(0,1)$. To six decimal places, the limit is $0.868026$ on orbits that reach the fixed point and $0.906621$ on orbits that reach the two-cycle. Those inputs form a countable set. Every other input has the four-cycle mean $0.904003$. All three roundings follow from rational bounds. [Classification theorem](MuonMargin/JordanLimits.lean) · [Proof of the basin classification](MuonMargin/JordanBasin.lean)

The two training theorems in Section 3 allow a Lebesgue-null set of exceptional scalar inputs. For every finite strictly separable sample and every initial matrix, the feedback theorem constructs positive steps and inner counts that give $-\log L(W_T)=\mu\gamma_{\rm op} S_T+O(1)$ and $\gamma_{\rm op}-\rho_T=O(1/S_T)$. The steps tend to zero and their sum diverges. [Feedback theorem](MuonMargin/RegularFeedback.lean) · [Jordan specialization](MuonMargin/JordanRecovery.lean)

For the prescribed-count theorem, one deterministic sequence of inner counts and one Borel probability law on entire outer step sequences are chosen before the matrix dimensions, the sample and the initialization. For each fixed sample and initialization, both estimates hold almost surely. A deterministic choice of outer steps therefore exists for each such sample with the same prescribed counts. For Jordan’s quintic, Lean derives this result from the scalar classification above. [Quantifiers and training rates](MuonMargin/Model.lean#L244) · [Prescribed-count theorem](MuonMargin/Prescribed.lean) · [Jordan specialization](MuonMargin/JordanPrescribed.lean)

## Deterministic blocks for Jordan’s quintic

The manuscript constructs two diagonal examples for which a prescribed long-block schedule converges to a margin strictly below the optimum. Repeating the examples gives failure from zero. In each fixed matrix dimension the guaranteed margin fraction is strictly above the ratio of the two extreme positive orbit means. For harmonic steps, a fixed pair of diagonal examples admits a single initialization with strictly suboptimal limiting margin whenever the four consecutive counts have a superlogarithmic base count. This includes the squared-logarithmic rule for every positive harmonic prefactor. The same example works for power steps with exponent between one half (exclusive) and one (inclusive), whenever the base count grows faster than accumulated step size plus logarithmic time. Only the presence of all four residues modulo four in each block is needed. The initial matrix may depend on the schedule and stabilizer. For every prescribed positive stabilizer a finite, equally weighted sample on three diagonal coordinates fails from zero. For unequal residue frequencies in a fixed block, even one diagonal example fails from zero, with a limiting margin given by a four-term formula. Together these results rule out every fixed periodic pattern under the fast-count and power-step hypotheses. Recovery with a single deterministic schedule on all real samples remains open.

Lean verifies the exact margins on the rational examples, the coordinate-ratio limit under bounded transverse displacement, invariance of the actual training trajectory under matched sample repetition, countability of the exceptional mass phases, the quantitative separation of nearby four-count inputs, the uniform control of a whole interval of scalar responses at one preimage, the transverse intermediate value argument, and the selection of one initial state from compact finite-horizon constraints. The manuscript proves the phase estimates, the full dynamical trapping argument and the exact enlargement giving failure from zero. [Two-example geometry](MuonMargin/TrapGeometry.lean) · [Repeated examples](MuonMargin/RepeatSample.lean) · [Exceptional phases](MuonMargin/ExceptionalMass.lean) · [Four-count estimates](MuonMargin/JordanSensitivity.lean) · [Escape criterion](MuonMargin/CompactEscape.lean) · [Exact predecessor and compact selection](MuonMargin/BackwardTrapping.lean) · [Strict residue drift](MuonMargin/ResidueDrift.lean)

## The dilation obstruction for Jordan’s coefficients

Write $S_t$ for the sum of the outer steps before iteration $t$. Suppose the steps tend to zero and their sum diverges. Suppose also that the inner count rises by only a bounded amount on each late interval with $S_t-S_j\le 1$.

1. **Every finite separable sample.** Dilate the examples by $\alpha$. At every sufficiently large scale the loss tends to zero. The late classifier, normalized in Frobenius norm, stays within $C/\alpha$ of the Frobenius max-margin direction. The constant is independent of $\alpha$. The starting iteration may depend on it. [Main theorem](MuonMargin/Results.lean)
2. **Every fixed scale.** Suppose that for every $v>0$, the increase in the logarithm of the linear amplification is eventually at most $D+v(S_t-S_j)$, with the same $D$. Then the normalized classifier converges to the Frobenius max-margin direction at every fixed scale. The proof also gives the limiting operator-norm margin. [Frobenius limit](MuonMargin/Results.lean) · [Spectral margin](MuonMargin/Spectral.lean)
3. **The sharp loss of spectral margin.** If $r$ is the smaller matrix dimension, the large-scale limiting fraction of the optimal spectral margin is at least $2/(1+\sqrt r)$ for every sample. The single matrix $\mathrm{diag}(1+\sqrt r,1,\ldots,1)$ attains equality in each square dimension. Thus these schedules can lose arbitrarily much spectral margin even on one example. [Universal bound](MuonMargin/WidthRatio.lean) · [Attaining matrices](MuonMargin/Sharpness.lean)
4. **A two-by-two obstruction to universal recovery.** On the single example $\alpha\,\mathrm{diag}(2,1)$, the late spectral margin divided by its optimum differs from $5/6$ by at most $C/\alpha^2$. The identity attains the optimal unscaled score of $3$. The Frobenius direction has spectral margin $5/2$. Lean derives both diagonal entry recursions from the full matrix update. [Matrix obstruction](MuonMargin/DiagonalMatrix.lean)

Consequently a prescribed schedule with vanishing outer steps that recovers the spectral margin on every sample must admit arbitrarily large count increases on unit intervals of accumulated step size. The logarithmic-count schedule with fixed harmonic step coefficient fails this test. For this oscillatory update, the existence of one deterministic pair of sequences that works for every real sample remains open. [Schedule examples](MuonMargin/Schedules.lean)

## How the code represents training

[The model](MuonMargin/Model.lean) chooses a right singular basis from the spectral theorem for the Gram matrix. It applies the same scalar polynomial to every singular value. The construction includes rectangular and rank-deficient gradients. The proofs control the [scalar iteration](MuonMargin/Scalar.lean), [amplified loss](MuonMargin/Amplification.lean), and [training direction](MuonMargin/Selection.lean).

## Verification

Run `lake exe cache get`, `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The audit checks the axiom dependencies of every project declaration, including private lemmas. To replay the independent Palomar check with both external kernels, run `./scripts/verify-comparator.sh` in an environment with user namespaces enabled.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Palomar metadata](formalization.yaml) · [Comparator targets](comparator.json) · [GitHub Actions](https://github.com/lowrank/muon-margin-lean/actions/workflows/lean.yml)

Licensed under [Apache-2.0](LICENSE).
