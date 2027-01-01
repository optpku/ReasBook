# From manuscript to Lean

The entry point [Book.lean](../Book.lean) follows the numbering in the paper.
Names in the table are relative to `BFGS` unless a different namespace is given.
Some short files in `Book/` check the interfaces of proofs in `ReasLib/`.
The links below go to the definitions and proofs themselves.

| Manuscript | Lean declarations | What to check |
| --- | --- | --- |
| Definition 1 | [`QConvergence`](../ReasLib/Analysis/Convergence/QOrder.lean) | Error, Q-superlinear convergence, power bounds and the supremum defining Q-order. |
| Algorithm 1 | [`BFGS.IsTrajectory`](../ReasLib/Optimization/BFGS/Trajectory.lean), [`BFGS.update`](../ReasLib/Optimization/QuasiNewton.lean) | The examples take the identity as the initial matrix. The runs never terminate. |
| Lemma 1 | [`initialStep`, `realization`](../ReasLib/Optimization/BFGS/Realization.lean) | Strict convexity gives the first step's sign. The geometric conditions yield matrices and step sizes. |
| Lemma 2 | [`ProjectionRun`](../ReasLib/Optimization/BFGS/ProjectionRun.lean) | The projection recurrence, orthogonality, nonzero gradients and exact norm identities. |
| Lemma 3 | [`ScalarData`](../ReasLib/Optimization/BFGS/ScalarTest.lean) | The scalar argument uses gradient norms. Lemma 2 supplies the recurrence for successive ratios. |
| Lemma 4 | [`lemma4`](../Book/Lemma_4.lean), [`Levels.rates`](../ReasLib/Optimization/BFGS/LevelRates.lean) | Decreasing levels, separation, flatness and the two rate properties. |
| Lemma 5 | [`cutoff_spec`, `smooth_interpolation`](../ReasLib/Optimization/BFGS/Interpolation.lean) | The construction fixes one admissible cutoff. It proves the gradient identities, all derivatives at zero and a global Hessian bound. |
| Theorem 6 | [`smooth_construction`, `theorem6`](../Book/Theorem_6.lean) | The dimension, starting radius, Hessian tolerance and modulus are arbitrary within the stated bounds. |
| Corollary 7 | [`corollary7_exists`](../Book/Corollary_7.lean) | Apply Theorem 6 with the logarithmic modulus. |
| Lemma 8 | [`Sextic.lemma8`](../Book/Lemma_8.lean) | Two analytic branches on a common box, the limiting formulas and Lipschitz estimates. |
| Lemma 9 | [`Sextic.lemma9`](../Book/Lemma_9.lean) | Every strictly increasing schedule with sufficiently late first index works with a common error constant. |
| Theorem 10 | [`sextic_construction`, `theorem10`](../Book/Theorem_10.lean) | One strongly convex polynomial, two vanishing ratios and both divergence limits on the same subsequence. |
| Corollary 11 | [`corollary11_exists`](../Book/Corollary_11.lean) | Q-order one for the fixed sextic with an arbitrarily small initial distance. |
| Corollary 12 | [`Ext.corollary12`, `Ext.smooth_extension`, `Ext.sextic_extension`](../Book/Corollary_12.lean) | Existence and uniqueness of the common sequence of iterates for each construction. |

## Hypotheses and scope

* The modulus is positive on the positive ray and tends to zero from the right.
  No monotonicity is assumed. Unbounded limit superior means exceeding every
  real threshold infinitely often.
* The cutoff equals one up to radius $1/2$ and vanishes from radius $3/4$ onward.
  The bumps use scale $E_k/4$. Theorem 6 gives one uniform Hessian bound strictly
  below the input tolerance.
* The [fixed sextic](../Book/Sextic.lean) has two variables. The proof uses the
  [branch fixed point](../ReasLib/Optimization/BFGS/BranchFixedPoint.lean) and
  [subsequence choice](../ReasLib/Optimization/BFGS/Schedule.lean).
* The [extension rules](../ReasLib/Optimization/BFGS/Extensions.lean) allow any
  convex Broyden parameter sequence in $[0,1]$. L-BFGS uses a positive scalar
  seed at each iteration and reads the last $m\geq 1$ pairs in chronological order.
* The unnumbered discussions of uncountably many starting points and of embedding
  the sextic in higher dimensions are outside the formalized claims.
