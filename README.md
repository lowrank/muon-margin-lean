# Margin selection for polynomial Muon updates

The Lean 4.35 development follows the matrix trajectory in the accompanying paper. The signed examples can be any finite strictly separable sample of real rectangular matrices. The loss is exponential, momentum is zero, and the stabilizer is fixed and positive.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Bibliography](paper/paper.bib)

To rebuild the manuscript, run `latexmk -pdf -outdir=build paper.tex` from `paper/`.

## Spectral-margin recovery

The fixed-point theorem proves both rates on the actual training iterates. With $S_T$ the accumulated outer step size, the negative log loss differs from $\gamma_{\rm op}S_T$ by a bounded amount, and the normalized margin differs from the optimum by $O(1/S_T)$. The theorem uses the paper’s squared-logarithmic inner count. For Newton–Schulz and every polynomial above the cubic and bounded by one on the unit interval, the smaller logarithmic count suffices when the harmonic step coefficient times the maximum nuclear norm of an example is at most one. [Recovery theorems](MuonMargin/RecoverySchedules.lean) · [Matrix recurrence](MuonMargin/PolynomialTraining.lean)

For the general quintic with coefficients $a,b,c$, Lean gives the finite-count cubic error and proves that $b/[a(a^2-1)]$ is the smallest uniform constant under the invariant-interval hypotheses. For Jordan’s coefficients it proves existence of a locally attracting orbit of exact period four, bounds its mean between 0.903 and 0.905, and proves convergence of four-count matrix averages at a fixed gradient whenever its positive singular inputs have the required scalar averages. [Sharp cubic bound](MuonMargin/Polynomial.lean) · [Four-count averages](MuonMargin/FourCycle.lean) · [Jordan’s periodic orbit](MuonMargin/JordanCycle.lean)

For arbitrary finite sets of inner counts, if their scalar response means converge to the same positive value $\mu$ at **every** input in $(0,1)$, Lean constructs counts on the evolving gradient. The outer steps are harmonic. The negative log loss is $\mu\gamma_{\rm op}S_T+O(1)$, and the margin error is $O(1/S_T)$ on every finite separable sample. A single choice of count balances the matrix displacement and the score error. [Feedback recovery](MuonMargin/Feedback.lean) · [Finite count averages](MuonMargin/OrbitMeans.lean)

For Jordan’s quintic, the average of four consecutive inner iterates tends to $\mu\approx0.904003$ on the attracting four-cycle’s basin, which contains almost every positive normalized input. The other two limits are $z\approx0.868026$ for orbits that reach the fixed point and $\nu\approx0.906621$ for orbits that reach the two-cycle. The paper proves recovery under this almost-everywhere condition. Its preparatory motion, full-measure basin proof and prescribed-count theorem remain to be formalized. [Paper](paper/paper.pdf)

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
