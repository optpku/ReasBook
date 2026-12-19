# On the nonconvergence of the DFP method

**Published reading (v4.32.0):** [Verso](https://optpku.github.io/ReasBook/versions/v4.32.0/papers/dfp_wolfe_local/) · [Documentation](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFP_wolfe_local/Paper.html) · [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/)

**Project-level formalization contributors:** Zichen Wang.

Project-level formalization credit is recorded in the [catalog](https://github.com/optpku/ReasBook/blob/90ac3dd3a968313d0da7a3137680aa895af6a69a/README.md#papers); it is separate from the original reference authors and per-file Lean authorship.

[Center-manifold statements](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/Paper.html) · [v21 statements](https://optpku.github.io/ReasBook/versions/v4.32.0/docs/ReasBook/DFPWolfe/V21/Paper.html) · [v21 theorem map](https://optpku.github.io/ReasBook/versions/v4.32.0/theorem-maps/papers/dfp_wolfe_local/v21/?view=paper)

[Reviewer: deployed center-manifold snapshot](https://reasbook.reaslab.io/review/books/dfp_wolfe_local/)

This is a catalog link folder on `main`. The `v4.32.0` source preserves the center-manifold construction and the v21, November 17, November 24 and December 18 polar routes.

- The authors are Benqi Liu, Zichen Wang, Zaiwen Wen, Yaxiang Yuan and Liwei Zhang.
- The [earlier arXiv version](https://arxiv.org/html/2608.21708v1) and the October 9, 2026 v21 submission are historical references.
- Zichen Wang ([@imathwy](https://github.com/imathwy)) contributed the Lean formalization under the Apache License, Version 2.0.

**[Open the source on `v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/)**

## December 18 manuscript

The [20251218 Lean entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean)
covers Theorems 1–2, Lemmas 3–6, Theorem 7, Corollary 8 and Lemma 9.
Lemma 4 fixes the growth rates at `1/2` and `3/2` and separates the exact
initial matrix from the even expansion that holds from cycle one onward.
The construction works for arbitrary admissible strong Wolfe
parameters and every Hessian exponent strictly between zero and one.
The planar convergence theorem assumes weak Wolfe and a locally Lipschitz
Hessian. Section 5 gives conditional finite-data certificates.

The [map sources](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/theorem-map/mp20251218/)
contain a 9-result paper graph and a 313-theorem Lean graph.
The [reading manifest](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/tools/verso_modules.json)
adds 17 Verso sections. The December 18 Docs, Verso and map pages await
publication. The published links above point to the earlier release.

With this addition the DFP project has 570 Lean files and 175,073 lines on
`leanprover/lean4:v4.32.0`. All 462 theorems and lemmas in the 17 new modules
are proved. The 313 public results use only `propext`, `Classical.choice` and
`Quot.sound` in the kernel audit.

## Proof versions

| Version | Source | Coverage |
| --- | --- | --- |
| Original center-manifold construction | [Original entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/Paper.lean) | Complete counterexample, identity initialization, sharp Hölder regularity and planar convergence. |
| October 9, 2026 v21 polar construction | [v21 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/V21/Paper.lean) · [Correspondence](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/V21/) | Complete numbered results 1–8, quantitative identity initialization, same-witness sequence comparisons and complete-turn geometry. |
| November 17 general polar proof | [20251117 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/Latest/Paper.lean) | General polar construction and planar convergence. |
| November 24 polar proof | [20251124 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251124/Paper.lean) | Historical fixed recurrence with a partial Theorem 4. |
| December 18 adaptive polar proof | [20251218 entry](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/DFP_wolfe_local/DFPWolfe/MP20251218/Paper.lean) | All nine numbered results and conditional finite-data certificates. |

The v21 counterexample retains the source polar recurrence and explicit cutoff
interpolation. Its independent Proposition 8 follows graph-transform iterate
bounds and Arzelà–Ascoli. The separate Section 6 interpolation retains the
manuscript's disjoint-open-ball premise and eventual support-radius orders;
it does not assert a hatted Wolfe counterexample.

The [v21 graph source](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/DFP_wolfe_local/theorem-map/v21/)
has an eight-node paper-numbered view and a detailed compiled-declaration view.
Numbered nodes quote the exact manuscript statement above the corresponding
Lean code; all projected edges retain compiled witness paths and immutable
GitHub source links. The original proof's graph and quoted statements remain
available separately.

The earlier two-route snapshot had 502 Lean files, 144,521 physical lines and 5,550
declaration heads, with no `sorry`, `admit` or custom axioms. The final v21 audit
checked 182 kernel axiom reports using only `propext`, `Classical.choice` and
`Quot.sound`. Comparator has not been rerun for this route.

The historical Docs source plan covered 498 reachable modules. The 21-route Verso manifest
preserves all original reading URLs and adds the complete v21 results. Docs,
Verso and both dependency maps are published in
[site-20261105T034713Z-fe8615a941bf](https://github.com/optpku/ReasBook/releases/tag/reasbook-site-20261105T034713Z-fe8615a941bf).
Both maps provide paper-numbered and Lean-declaration views. The published
resources use the immutable source snapshot
[`dac77d53`](https://github.com/optpku/ReasBook/commit/dac77d532d2d28352c5a2af2f9a3a3a1256be1a6).
