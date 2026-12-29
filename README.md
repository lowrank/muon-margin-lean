# A necessary growth condition for spectral margin recovery by Muon

This project formalizes the paper's main theorem and its obstruction to universal spectral recovery in Lean 4.35. The algorithm is full-batch Muon with the original quintic, zero momentum, the exponential loss and a fixed positive stabilizer. The training sample may consist of any finite collection of strictly separable real rectangular matrices.

## Results

Write $S_t$ for the sum of the outer steps before iteration $t$. Suppose the steps tend to zero and their sum diverges. Suppose also that the inner count rises by only a bounded amount on each late interval with $S_t-S_j\le 1$.

1. **Every finite separable sample.** Dilate the examples by $\alpha$. At every sufficiently large scale the loss tends to zero. The late classifier, normalized in Frobenius norm, stays within $C/\alpha$ of the Frobenius max-margin direction. The constant is independent of $\alpha$. The starting iteration may depend on it. [Main theorem](MuonMargin/Results.lean)
2. **Every fixed scale.** Suppose that for every $v>0$, the increase in the logarithm of the linear amplification is eventually at most $D+v(S_t-S_j)$, with the same $D$. Then the normalized classifier converges to the Frobenius max-margin direction at every fixed scale. The proof also gives the limiting operator-norm margin. [Frobenius limit](MuonMargin/Results.lean) · [Spectral margin](MuonMargin/Spectral.lean)
3. **The sharp loss of spectral margin.** If $r$ is the smaller matrix dimension, the large-scale limiting fraction of the optimal spectral margin is at least $2/(1+\sqrt r)$ for every sample. The single matrix $\mathrm{diag}(1+\sqrt r,1,\ldots,1)$ attains equality in each square dimension. Thus these schedules can lose arbitrarily much spectral margin even on one example. [Universal bound](MuonMargin/WidthRatio.lean) · [Attaining matrices](MuonMargin/Sharpness.lean)
4. **A two-by-two obstruction to universal recovery.** On the single example $\alpha\,\mathrm{diag}(2,1)$, the late spectral margin divided by its optimum differs from $5/6$ by at most $C/\alpha^2$. The identity attains the optimal unscaled score of $3$. The Frobenius direction has spectral margin $5/2$. Lean derives both diagonal entry recursions from the full matrix update. [Matrix obstruction](MuonMargin/DiagonalMatrix.lean)

Consequently a prescribed schedule with vanishing outer steps that recovers the spectral margin on every sample must admit arbitrarily large count increases on unit intervals of accumulated step size. The logarithmic-count schedule with fixed harmonic step coefficient fails this test. The existence of a universal schedule with sufficiently fast increases remains open. [Schedule examples](MuonMargin/Schedules.lean)

## How the code represents training

[The model](MuonMargin/Model.lean) chooses a right singular basis from the spectral theorem for the Gram matrix. It applies the same scalar polynomial to every singular value. The construction includes rectangular and rank-deficient gradients. The proofs control the [scalar iteration](MuonMargin/Scalar.lean), [amplified loss](MuonMargin/Amplification.lean), and [training direction](MuonMargin/Selection.lean).

## Verification

Run `lake exe cache get`, `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The audit checks the axiom dependencies of every project declaration, including private lemmas. To replay the independent Palomar check with both external kernels, run `./scripts/verify-comparator.sh` in an environment with user namespaces enabled.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Palomar metadata](formalization.yaml) · [Comparator targets](comparator.json) · [GitHub Actions](https://github.com/lowrank/muon-margin-lean/actions/workflows/lean.yml)

Licensed under [Apache-2.0](LICENSE).
