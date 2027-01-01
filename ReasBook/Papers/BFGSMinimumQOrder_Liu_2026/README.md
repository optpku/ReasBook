# Arbitrarily Slow Q-Superlinear Convergence of BFGS with Exact Line Search

Benqi Liu, Chenyi Li, Yin Liu and Zaiwen Wen

**[Lean source on v4.32.2](https://github.com/optpku/ReasBook/tree/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/)** · [Proof index](https://github.com/optpku/ReasBook/blob/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/docs/FORMALIZATION_MAP.md) · [Verification record](https://github.com/optpku/ReasBook/blob/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/comparator-verification.md)

The formalization gives a smooth example in every dimension at least two
and a single strongly convex sextic in two dimensions. Both constructions
attain Q-order one. They also give arbitrarily slow decay of the ratio of
successive errors, with the same iterates for the convex Broyden class and
L-BFGS under the stated initializations and exact line search.

## Comparator verification

All 11 targets passed on Lean 4.32.2. They cover Theorems 6 and 10 and
Corollaries 7, 11 and 12, including expanded checks of both main theorems.
The [verification record](https://github.com/optpku/ReasBook/blob/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/comparator-verification.md) lists the targets
and the scope of the independent checks.

## Code credits

Yin Liu ([@Yin-LIU](https://github.com/Yin-LIU)) and
Chenyi Li ([@chenyili0818](https://github.com/chenyili0818)) contributed the
BFGS formalization. Zichen Wang ([@imathwy](https://github.com/imathwy))
contributed supporting lemmas.
See [authorship](https://github.com/optpku/ReasBook/blob/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/AUTHORSHIP.md) and [licenses](https://github.com/optpku/ReasBook/blob/v4.32.2/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026/THIRD_PARTY_NOTICES.md).

## Earlier release

The previous manuscript was titled *The Minimum Q-Order of BFGS with Exact Line
Search Is One* ([arXiv:2609.00596](https://arxiv.org/abs/2609.00596)).
The following reading resources were published for that version.
Use the source and proof index above for the revised numbering.

[Verso](https://optpku.github.io/ReasBook/versions/v4.32.2/papers/bfgsminimumqorder_liu_2026/) · [Documentation](https://optpku.github.io/ReasBook/versions/v4.32.2/docs/ReasBook/BFGSMinimumQOrder_Liu_2026.html) · [Theorem map](https://optpku.github.io/ReasBook/versions/v4.32.2/theorem-maps/papers/bfgsminimumqorder_liu_2026/) · [Reviewer](https://reasbook.reaslab.io/review/books/bfgsminimumqorder_liu_2026/)
