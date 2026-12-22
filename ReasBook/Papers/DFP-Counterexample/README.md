# On the nonconvergence of the DFP method

**Adaptive polar proof** · [Interactive theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp-counterexample/?view=paper) · [Lean graph](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp-counterexample/?view=lean#strongWolfeCounterexample) · [Docs](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/AdaptivePolar/Paper.html) · [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-guide/) · [Lean entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Paper.lean) · [MATLAB experiments and data](https://github.com/bqliu815/DFP-Counterexample)

The authors are Benqi Liu, Zichen Wang, Zaiwen Wen, Yaxiang Yuan and Liwei Zhang.
[Zichen Wang](https://github.com/imathwy) contributed the Lean formalization
under the Apache License, Version 2.0. The [catalog](https://github.com/optpku/ReasBook#papers)
records project credit. Each Lean file lists its code authors.

**[Open the source on `v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP-Counterexample/)**

## Main results

For any admissible strong Wolfe parameters and any exponent 0 < β < 1,
Theorem 1 constructs a strongly convex objective with a β-Hölder Hessian.
The gradient norms tend to one and the iterates accumulate on a circle.
In the plane, Theorem 2 proves convergence for strongly convex objectives
with a locally Lipschitz Hessian near the initial level set, even under weak Wolfe.

### Theorem index

Select a result to open its Lean statement and proof in the [Lean source](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/).

| Result | Statement |
| --- | --- |
| [Theorem 1](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L437-L446 "strongWolfeCounterexample") | Strong Wolfe counterexamples in every dimension ≥ 2, with a sharp Hessian Hölder exponent. |
| [Theorem 2](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Convergence/Planar.lean#L497-L514 "planarConvergenceOfStrongConvex") | Planar convergence under strong convexity, weak Wolfe and a locally Lipschitz Hessian near the initial level set. |
| [Lemma 3](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Step.lean#L30-L49 "uniquePolarStep_iff") | The [polar step formula (i)](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Step.lean#L58-L78 "polarStepFormula") and the [inverse Hessian update (ii)](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Step.lean#L145-L174 "polarInverseUpdate_iff"). |
| [Lemma 4](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Polar/Entries.lean#L388-L433 "concreteEntryContinuation") | Uniform odd and even matrix estimates and reciprocal scale bounds. |
| [Lemma 5](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L336-L361 "Example.concreteGeometry") | Radial products, separation of iterates and Wolfe ratios. |
| [Lemma 6](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L367-L388 "Example.concreteRealization") | Interpolation with a 1/2-Hölder Hessian. |
| [Theorem 7](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Construction/Wolfe.lean#L616-L621 "Example.concreteCounterexample") | An explicit planar example with strong Wolfe parameters 1/4 and 1/2. |
| [Corollary 8](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Counterexample.lean#L450-L464 "identityInitialization") | A counterexample starting from the identity inverse Hessian approximation. |
| [Lemma 9](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/DFPWolfe/AdaptivePolar/Convergence/Degeneration.lean#L664-L680 "planarDegeneration") | Vanishing projected distance and smallest eigenvalue under planar nonconvergence. |

**Lemma 4.** The bounds for $\tau_j^{-3/2}$ use the fixed rates 1/2 and 3/2.
The odd expansion starts at $j = 0$. The even expansion starts at $j = 1$,
with the initial matrix $Z_0$ given separately.

### Comparator verification

**All 13 Lean declarations covering the nine numbered results passed Comparator.**
Their statements and the definitions they use matched the reference formalization.
Lean’s default kernel accepted the proofs using only `propext`, `Classical.choice`
and `Quot.sound`. The [verification record](comparator-verification.md)
lists the declarations, source snapshots and kernel output.

### Proof dependencies

The [interactive theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp-counterexample/?view=paper) shows all nine numbered results and
the 13 dependencies in the paper. Select [Lemma 4](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp-counterexample/?view=paper#lemma-4) to read the
matrix estimates alongside the Lean proof. The two views use the same
[ReasBook theorem graph reader](https://github.com/optpku/ReasBook/tree/main/sdk/theorem_graph/) as the other papers.

The [Lean graph](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp-counterexample/?view=lean#strongWolfeCounterexample) covers 313 public results and 651 dependencies.
An arrow in the paper map means a proof uses the earlier result or adapts
its argument. The Lean graph follows references between public theorems
through intermediate definitions and helper constants. For example, a proof
can adapt the estimates of Lemma 4 without invoking its Lean theorem.
Select an equation number in a statement to read the formula in context.

Choose **Neighborhood** to trace a single proof, or **Full graph** to
explore all declarations. **Stmt** and **Proof** filter the edges by origin.

### Verso reading order

Start with the [reading guide](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-guide/) or use the
[API index](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/AdaptivePolar/Paper.html) to find a declaration. Each section links to its Lean source.

| Topic | Sections |
| --- | --- |
| Main results | [Reading guide](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-guide/) · [Counterexample and identity initialization](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-counterexample/) · [Planar convergence](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-planar/) |
| Polar recurrence | [Polar step](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-step/) · [First two updates](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-worked-cycle/) · [Continuation](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-cycles/) · [Matrix entries](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-entries/) |
| Construction | [Orbit geometry and interpolation](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-trajectory/) · [Explicit example](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-wolfe/) · [General parameters](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-parameters/) |
| Convergence | [Secant degeneration](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-degeneration/) |
| Asymptotics | [Projection](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-projection/) · [Spectrum](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-spectrum/) · [Orbit asymptotics](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-orbit/) |
| Section 5 | [Cutoff](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-cutoff/) · [Finite interpolant](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-interpolant/) · [Adaptive turns and data conditions](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp-counterexample/sections/adaptive-prescription/) |

Section 5 proves conditional certificates. The Wolfe ratio tests and the
coefficient bound are hypotheses on the data. The
[data checker](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP-Counterexample/tools/check_finite_data.py) verifies them separately.

### Lean verification

All 462 theorems and lemmas across the 17 modules of the adaptive polar proof
are proved with `leanprover/lean4:v4.32.0`. The kernel audit of the 313 public
results found only `propext`, `Classical.choice` and `Quot.sound`.

Use `import DFPWolfe.Paper` for the numbered results. `DFPWolfe.Support` exports
the auxiliary polar constructions and convergence results.

From the ReasBook Lean project directory with dependencies available, run
`lake env lean Papers/DFP-Counterexample/Paper.lean`. From this paper directory,
run `python3 -m unittest discover -s tools` for the graph and reading checks.

To refresh the map, use the ReasBook theorem graph SDK's `Extract.lean` on
the compiled environment with project ID `AdaptivePolar`, root module
`DFPWolfe.AdaptivePolar.Paper` and an empty `rootModules` array. The following
command takes its JSON output, the matching external manuscript, Pandoc and
KaTeX 0.16.22. Use the reviewed source commit for `REVISION` at publication.

```sh
python3 tools/generate_adaptive_graph.py \
  --manuscript "$MANUSCRIPT" --compiled "$EXTRACT_JSON" --revision "$REVISION" \
  --output theorem-map/adaptive \
  --renderer node tools/render_paper_math.cjs "$KATEX_JS"
```

## Reproducing the finite-data checks

The [experiment repository](https://github.com/bqliu815/DFP-Counterexample) contains the MATLAB code and a
[reproduction guide](https://github.com/bqliu815/DFP-Counterexample/blob/main/docs/REPRODUCIBILITY.md) for Figures 2 and 3.
Download `DFP-Section5-data.zip` from the [Section 5 release](https://github.com/bqliu815/DFP-Counterexample/releases/tag/section5-data-20261217).
With NumPy, SciPy and h5py available, run the following command from this directory.

```sh
python3 tools/check_finite_data.py DFP-Section5-data.zip
```

The script checks the archive hash and all 19 file digests. It treats the
stored coordinates, corrections and support radii as exact dyadic rationals.
Integer comparisons verify disjointness, the coefficient bound and strong
Wolfe inequalities at all 200000 prescribed steps. The script also computes
the four Bernstein bounds exactly and checks the recorded DFP and BFGS traces
numerically. These checks concern the stored data. Identifying the rounded
trajectory with an exact real recurrence is outside the Lean statements.
