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
