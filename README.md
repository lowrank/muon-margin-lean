# A necessary growth condition for spectral margin recovery by Muon

This Lean 4.35 project studies full-batch Muon with the original quintic, zero momentum, the exponential loss and a fixed positive stabilizer. It asks how fast the number of inner iterations must grow if one schedule is to recover the operator-norm max-margin on every finite separable sample.

Write $S_t$ for the sum of the outer steps before iteration $t$. Suppose the steps tend to zero and their sum diverges. If the count rises by only a bounded amount on every late interval with $S_t-S_j\le 1$, then a single example $\alpha\,\mathrm{diag}(2,1)$ defeats the schedule.

For every sufficiently large scale $\alpha$, the late spectral margin, divided by its optimum, is within $C/\alpha^2$ of $5/6$. The constant is independent of $\alpha$. The iteration threshold may depend on $\alpha$. The fraction comes from the Frobenius direction, which has spectral margin $5\alpha/2$, while the identity attains $3\alpha$.

## The formal statements

- [Model](MuonMargin/Model.lean) defines the exact rational coefficients, the positive stabilization, accumulated outer time and both diagonal parameter updates.
- [Scalar estimates](MuonMargin/Scalar.lean) control every iterate of the quintic. The invariant intervals use exact Bernstein coefficients.
- [Count growth](MuonMargin/Growth.lean) proves the unit-interval reduction and the last-crossing estimate.
- [Diagonal training](MuonMargin/Diagonal.lean) proves divergence of the leading parameter entry and eventual confinement of the amplified input.
- [The obstruction](MuonMargin/Obstruction.lean) proves the quadratic error estimate and exhibits a data scale at which full spectral recovery fails.

The deterministic all-sample question remains open for schedules with arbitrarily large count rises in unit intervals. The manuscript also proves a Frobenius-direction theorem for general finite samples.

## Verification

Run `lake exe cache get`, `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The axiom audit checks every project declaration, including private lemmas. For the independent Palomar check, run `./scripts/verify-comparator.sh` in an environment with user namespaces enabled.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Palomar metadata](formalization.yaml) · [Comparator targets](comparator.json) · [CI](../../actions/workflows/lean.yml)

Licensed under [Apache-2.0](LICENSE).
