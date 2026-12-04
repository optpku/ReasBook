# Higher-derivative conjectures of Sendov

**Manuscript (2026).** Mukhiddin Ismoilov, Zhiqiang Li, Karim Rakhimov, and Chengliang Tan.

**Lean development.** Chengliang Tan, with Quokka. Submission account:
[@czdg7tg2jk-crypto](https://github.com/czdg7tg2jk-crypto). The first-derivative case
uses Terence Tao’s formalization of the classical theorem; see the
[upstream credits, revision and license](Sendov/Classical/UPSTREAM.md).

## Coverage

[Paper.lean](Paper.lean) imports the public results in manuscript order.

| Result | Lean declaration |
| --- | --- |
| Theorem A, directed distance to the zeros of the iterated derivative | `Polynomial.rootExcess_le` |
| Uniform sharpness and equality in degree `s + 1` | `Polynomial.sharpnessConstant_le`, `Polynomial.rootExcess_eq_iff` |
| Theorem 1.2, weighted derivative | `Polynomial.existsRootNearDerivativeCombination` |
| Corollary 1.3, convex hull | `rootConvexHullExcess_le` |
| Theorem B, quartic bound and equality | `Polynomial.rootExcess_le_two_div_sqrt_three`, `Polynomial.rootExcess_eq_two_div_sqrt_three_iff` |
| Theorem 1.4, four-point radius and equality | `Complex.enclosingRadius_ge_sqrt_three_div_two`, `Complex.enclosingRadius_eq_sqrt_three_div_two_iff` |

For Theorem A the pointwise proof calls `Sendov.Classical.sendov` at `s = 1`
and applies Theorem 1.2 at larger orders. For Lemma 3.6 the proof uses integer
exponents and the strict case `0 ≤ B < A`; the manuscript also treats real
exponents and `B = A`. For Lemma A.1 the code applies positivity of a given
Bernstein expansion and supplies the individual certificates. The general
coefficient formula and minimum-coefficient bound are outside this contribution.

## Theorem dependency graph

![Proof dependencies for the two main bounds and their reductions](theorem-map/overview.svg)

Arrows point from a prerequisite to a result that uses it. The pointwise reduction
of Theorem A uses classical Sendov for the first derivative and Theorem 1.2 for
higher orders. Theorem B uses the four-point radius bound and its equality criterion.

The [interactive paper map](theorem-map/index.html) has 29 results and proof steps.
The [declaration map](theorem-map/index.html?view=lean) covers all 1,178 source
declarations, including private lemmas. Both views let readers inspect proof and
statement dependencies separately and open the declaration in the Lean source.
Edges come from the compiled environment. Paths through omitted helpers are
contracted to the next displayed declaration; Mathlib is outside the graph.
The nine-node image above uses the same contraction on the proof side alone.

To view the interactive maps locally, run the following from this paper directory,
then open `http://127.0.0.1:8000/`:

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory theorem-map
```

To regenerate, build the paper with the commands below, then run this from the
paper directory using Python 3.11+ and Node.js. The generator uses ReasBook's
compiled-environment extractor, dependency contraction and Graphviz viewer
from the [theorem graph SDK](https://github.com/optpku/ReasBook/tree/c90cfd9263dc1017944b0b84d53ba7a11928287a/sdk/theorem_graph).

```sh
python3 tools/generate_map.py /path/to/ReasBook-main
```

## Validation and source statistics

Lean `leanprover/lean4:v4.32.0`, with the Mathlib revision pinned by the version
branch. Run from the repository's `ReasBook/` directory:

```sh
lake build HigherDerivativeSendov_2026
lake env lean Papers/HigherDerivativeSendov_2026/Paper.lean
```

The paper directory (including the classical proof) contains 86 Lean files,
24,191 lines and 1,178 explicit declarations: 198 theorems, 787 lemmas and
193 definitions. All 985 theorem and lemma declarations have proof terms.
Source placeholders: 0 `sorry`, 0 `admit`.

### Comparator verification

**Accepted on 2 December 2026.** ReasBook's Comparator SDK returned
`accepted: true` and exit code `0`. The Lean 4.32.0 default kernel replayed
the exported proofs and reported `Lean default kernel accepts the solution`.
The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
The run used real Landrun on Linux with the external Nanoda kernel disabled.
[Verification log and structured verdict](https://github.com/czdg7tg2jk-crypto/ReasBook/actions/runs/46841110530/job/143321663481)

The [comparison project](../../verification/HigherDerivativeSendov_2026) checks
ten declarations from `Paper.lean`: Theorem A, its extremal example, uniform
sharpness and equality classification, Theorem 1.2, Corollary 1.3, and the
bound and equality criterion in each of Theorems B and 1.4. The Challenge
spells out the reference propositions. The Solution takes its types and proofs
directly from the paper. Both import the same definitions and use the project’s
proofs. The verdict covers these ten interfaces and their transitive proof
dependencies. Their correspondence with the mathematical manuscript is a
separate question.

The first comparison identified definitionally equal but syntactically
different typeclass paths for the complex metric and related structures.
Selecting the source instances locally in the Challenge gave an exact match
for every exported type. The paper’s declarations and proofs were unchanged.
[First run](https://github.com/czdg7tg2jk-crypto/ReasBook/actions/runs/46836333803)

To reproduce, use the [ReasBook Comparator SDK](https://github.com/optpku/ReasBook/tree/01343e7059a2dcb1d0c84fa27cd054a48eaa11fe/sdk/comparator)
and an upstream [Comparator v4.32.0 checkout](https://github.com/leanprover/comparator/tree/07bc4ea40f2266dcb861820a2ec1fa3244ed307f).
Set `REASBOOK_MAIN` and `COMPARATOR_ROOT` to their absolute checkout paths.
Set `LANDRUN_ADAPTER` to the absolute path of the Landrun adapter described below.
After building the paper, run from the repository's `ReasBook/` directory:

```sh
cd verification/HigherDerivativeSendov_2026
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update --keep-toolchain
"$REASBOOK_MAIN/sdk/comparator/bin/comparator" compare "$PWD" config.json \
  --comparator-root "$COMPARATOR_ROOT" \
  --lean4export-bin "$COMPARATOR_ROOT/.lake/packages/lean4export/.lake/build/bin/lean4export" \
  --landrun-bin "$LANDRUN_ADAPTER" --verify-outputs
```

The Linux run used real Landrun v0.1.17. Its adapter inserted `--` before the
child command and preserved every sandbox argument. The exact command and
adapter are in the [verification workflow](https://github.com/czdg7tg2jk-crypto/ReasBook/blob/201522dfbc690f5b54a4c2198ca698d7ee694f93/.github/workflows/sendov-comparison-run.yml).
