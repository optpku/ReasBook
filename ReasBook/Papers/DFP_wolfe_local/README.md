# On the nonconvergence of the DFP method

**Published reading (v4.32.0):** [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/) · [Documentation](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFP_wolfe_local/Paper.html) · [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/)

The project preserves the original center-manifold construction and four versions of the polar proof. The published links above describe the existing release. The December 18 reading resources await release.

| Route | Entry | Paper-facing resource |
| --- | --- | --- |
| Original center-manifold | [`DFPWolfe.Paper`](DFPWolfe/Paper.lean) | [Original theorem map](theorem-map/index.html?view=paper) |
| October 2026 v21 snapshot | [`DFPWolfe.V21.Paper`](DFPWolfe/V21/Paper.lean) | [Historical v21 map](theorem-map/v21/index.html?view=paper) |
| 20251117 polar proof | [`DFPWolfe.Latest.Paper`](DFPWolfe/Latest/Paper.lean) | [20251117 theorem DAG](theorem-map/latest/index.html?view=paper) |
| 20251124 polar proof | [`DFPWolfe.MP20251124.Paper`](DFPWolfe/MP20251124/Paper.lean) | [20251124 paper-numbered DAG](theorem-map/mp20251124/index.html?view=paper) |
| 20251218 polar proof | [`DFPWolfe.MP20251218.Paper`](DFPWolfe/MP20251218/Paper.lean) | [Paper DAG](theorem-map/mp20251218/index.html?view=paper) · [Lean DAG](theorem-map/mp20251218/index.html?view=lean) |

## December 18 manuscript

The [December 18 entry](DFPWolfe/MP20251218/Paper.lean) formalizes the nine
numbered results of `20251218DFP/main(3).tex` by Benqi Liu, Zichen Wang,
Zaiwen Wen, Yaxiang Yuan and Liwei Zhang. The manuscript SHA-256 is
`2787abd8145024643430bad33bca339e5d8ef33227ee344c4f9b05a8db209816`.

For every dimension at least two, every admissible pair of strong Wolfe
parameters and every Hessian exponent strictly between zero and one,
the constructed orbit has gradient norms tending to one and a unit circle
of cluster points. In the plane, strong convexity and a locally Lipschitz
Hessian near the initial level set imply convergence under weak Wolfe.

Names in the table are relative to `DFPWolfe.MP20251218`.

| Result | Mathematical content | Lean declarations |
| --- | --- | --- |
| Theorem 1 | Strong Wolfe counterexample and sharp Hölder exponent | [`strongWolfeCounterexample`](DFPWolfe/MP20251218/Counterexample.lean) |
| Theorem 2 | Global planar convergence under weak Wolfe | [`planarConvergenceOfStrongConvex`, `planarConvergence`](DFPWolfe/MP20251218/Convergence/Planar.lean) |
| Lemma 3 | Polar step and inverse update | [`uniquePolarStep_iff`, `polarInverseUpdate_iff`](DFPWolfe/MP20251218/Polar/Step.lean) |
| Lemma 4 | Feasibility, entry expansions and fixed growth rates | [`concreteEntryContinuation`, `EntryBounds`](DFPWolfe/MP20251218/Polar/Entries.lean), [`Reference.rawCycle`, `concreteScaleAsymptotics`](DFPWolfe/MP20251218/Polar/Cycles.lean) |
| Lemma 5 | Radial products, separation and both Wolfe ratios | [`Example.concreteGeometry`](DFPWolfe/MP20251218/Counterexample.lean) |
| Lemma 6 | Interpolation and the uniform half-Hölder bound | [`Example.concreteRealization`](DFPWolfe/MP20251218/Counterexample.lean), [`realizeSeparatedData`](DFPWolfe/MP20251218/Construction/Trajectory.lean) |
| Theorem 7 | Planar example for parameters `(1/4, 1/2)` | [`Example.concreteCounterexample`](DFPWolfe/MP20251218/Construction/Wolfe.lean) |
| Corollary 8 | Identity initial inverse Hessian | [`identityInitialization`](DFPWolfe/MP20251218/Counterexample.lean) |
| Lemma 9 | Degeneration and the projected distance | [`planarDegeneration`](DFPWolfe/MP20251218/Convergence/Degeneration.lean) |

The exact initial matrix is stated separately in [Lemma 4](DFPWolfe/MP20251218/Polar/Entries.lean).
For every `j ≥ 0`, the reciprocal power `τⱼ^(−3/2)` lies between
`τ₀^(−3/2) + j/2` and `τ₀^(−3/2) + 3j/2`. With `s = τⱼ`, the
diagonal and mixed entries have the following uniform expansions.

| Matrix | Indices | Radial | Mixed | Tangential |
| --- | --- | --- | --- | --- |
| Even | `j ≥ 1` | `9/(4s²)` | `3/(2s) + 10√s + O(s)` | `2 + (35/3)s^(3/2) + O(s²)` |
| Odd | `j ≥ 0` | `9/(4s²) − 3/√s + O(1)` | `3/(4s) − 2√s + O(s)` | `5/4 − (2/3)s^(3/2) + O(s²)` |

The predicate `EntryBounds` pairs the odd matrix at cycle `j` with the
even matrix at cycle `j + 1`. Each uses its own scale. The same constant
controls all five remainders for every sufficiently small positive initial scale.

[Section 5](DFPWolfe/MP20251218/Finite/Prescription.lean) gives a finite
recursion and conditional certificates. The numerical positivity, feasibility,
Wolfe ratio and coefficient bounds on a particular data set remain hypotheses.
This formalization makes no claim to certify the reported floating-point run.

The [paper view](theorem-map/mp20251218/index.html?view=paper) contains
9 numbered statements, 101 rendered formulas and 13 dependencies with line
references to the manuscript. The [Lean view](theorem-map/mp20251218/index.html?view=lean)
shows 313 public theorem and lemma declarations and 651 dependency edges.
A path stops at the first displayed theorem reached through auxiliary constants
or definitions. The two views record different kinds of evidence. The
[Verso manifest](tools/verso_modules.json) adds 17 reading sections to the
21 earlier routes. The new API entry is `DFPWolfe.MP20251218.Paper`.

## Checking this edition

The project uses `leanprover/lean4:v4.32.0` and mathlib v4.32.0.
From the ReasBook Lean project directory with dependencies available, run
`lake env lean Papers/DFP_wolfe_local/Paper.lean`. From this paper directory,
run `python3 -m unittest discover -s tools` for the graph and reading checks.

| Scope | Lean files | Lines | Declaration heads | Theorems and lemmas proved | `sorry` | `admit` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All DFP routes | 570 | 175,073 | 7,251 | 6,138 / 6,138 | 0 | 0 |
| December 18 modules | 17 | 10,198 | 583 | 462 / 462 | 0 | 0 |

Counts include private helpers. The kernel audit of all 313 public theorems
and lemmas in the new namespace found only `propext`, `Classical.choice` and
`Quot.sound`. The reusable polar and scaling interfaces come from
`DFPWolfe.MP20251124.Results` and `DFPWolfe.MP20251124.SingleStepLimit`.

To refresh the map, use the ReasBook theorem graph SDK's `Extract.lean` on
the compiled environment with project ID `MP20251218`, root module
`DFPWolfe.MP20251218.Paper` and an empty `rootModules` array. The following
command takes its JSON output, the matching external manuscript, Pandoc and
KaTeX 0.16.22. Use the reviewed source commit for `REVISION` at publication.

```sh
python3 tools/generate_mp20251218_graph.py \
  --manuscript "$MANUSCRIPT" --compiled "$EXTRACT_JSON" --revision "$REVISION" \
  --output theorem-map/mp20251218 \
  --renderer node tools/render_paper_math.cjs "$KATEX_JS"
```

## Reproducing the finite-data checks

Download `DFP-Section5-data.zip` from the [Section 5 release](https://github.com/bqliu815/DFP-Counterexample/releases/tag/section5-data-20261217).
With NumPy, SciPy and h5py available, run the following command from this directory.

```sh
python3 tools/check_mp20251218_data.py DFP-Section5-data.zip
```

The script checks the archive hash and all 19 file digests. It treats the
stored coordinates, corrections and support radii as exact dyadic rationals.
Integer comparisons verify disjointness, the coefficient bound and strong
Wolfe inequalities at all 200000 prescribed steps. The script also computes
the four Bernstein bounds exactly and checks the recorded DFP and BFGS traces
numerically. These checks concern the stored data. Identifying the rounded
trajectory with an exact real recurrence is outside the Lean statements.

## Earlier manuscripts

The 20251117 manuscript uses the shared amsthm counter in source order. Its
paper-numbered results are:

- Lemmas 1–2: polar direction update and endpoint Wolfe ratios;
- Proposition 3: polar DFP realization;
- Lemmas 4–9: limiting cycle, parameter choice, cycle estimates, continuation,
  geometry, and interpolation;
- Theorem 10: the general strong-Wolfe counterexample;
- Corollary 11: identity initialization;
- Lemma 12: planar secant degeneration;
- Theorem 13: planar convergence.

The 20251117 DAG has 13 nodes and 19 reviewed proof dependencies. It is generated
from the 20251117 manuscript SHA256
`2a22ecf8e12959dd584a11732ba1836319eb16dd583059c283e4513b3dbbbdca`; its Lean
source links use immutable source commit
[`97fe7b8f`](https://github.com/imathwy/DFP_wolfe_local/commit/97fe7b8f1a2fa524f9ce5588a4190603db93946c).
The original and October 2026 v21 maps remain unchanged.

The 20251124 manuscript is exported as a separate paper-numbered route.
Its source-facing entry is [`DFPWolfe.MP20251124.Paper`](DFPWolfe/MP20251124/Paper.lean),
with Theorems 1–2, Lemmas 3 and 5–11, Corollary 12, and Lemma 13, and the
fixed construction recorded as Theorem 4.  The corresponding DAG has 13
nodes and 19 reviewed paper-order edges.  Its statement source is
`20251124-DFP/MP.zip/main.tex` with SHA256
`6a35c7bb5e2ffc6d5ede723ca8ebcc6909bf16bac10f27980e4fabb40ca23a2c`.  Its [Lean source links](https://github.com/optpku/ReasBook/tree/b905281c47d431d12c94af30c6d98ceae75ede76/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251124) point to the declarations in the graph.

Lemma 3 includes the search-step criterion and uniqueness. Lemma 5 covers arbitrary gradient factors tending to one. The fixed recurrence, its restoring derivative and reference contraction are formalized. The nonlinear continuation estimates and the resulting fixed-orbit geometry and interpolation needed for Theorem 4 remain open in that November snapshot. The December 18 manuscript uses a different adaptive construction.

- **Earlier manuscript authors:** Benqi Liu, Zichen Wang, Zaiwen Wen, Liwei Zhang, and Yaxiang Yuan
- **Contributor:** Zichen Wang ([@imathwy](https://github.com/imathwy))
- **License:** Apache License, Version 2.0
