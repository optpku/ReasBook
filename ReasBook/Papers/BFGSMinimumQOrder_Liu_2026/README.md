# Arbitrarily Slow Q-Superlinear Convergence of BFGS with Exact Line Search

Benqi Liu, Chenyi Li, Yin Liu and Zaiwen Wen

For any positive function $\omega(t)$ tending to zero as $t\downarrow0$, an
exact-line-search BFGS run can converge Q-superlinearly while its error ratio
$E_{k+1}/E_k$ fails to be $O(\omega(E_k))$. Here $E_k$ is the distance to the
minimizer. The constructions start from the identity Hessian approximation.

| Result | Lean source | Conclusion |
| --- | --- | --- |
| Theorem 6 | [`BFGS.theorem6`](Book/Theorem_6.lean) | In any dimension at least two, a smooth strongly convex objective can have Hessian uniformly as close to the identity as desired. |
| Corollary 7 | [`BFGS.corollary7_exists`](Book/Corollary_7.lean) | A logarithmic choice of $\omega$ gives Q-order exactly one. |
| Theorem 10 | [`BFGS.theorem10`](Book/Theorem_10.lean) | A single strongly convex sextic in two variables suffices. For each $\omega$, both $E_{k+1}/E_k$ and $E_{k+2}/E_k^4$ tend to zero and exceed every constant times $\omega(E_k)$ along a common subsequence. |
| Corollary 11 | [`BFGS.corollary11_exists`](Book/Corollary_11.lean) | Initial points arbitrarily close to zero give Q-order one on that fixed sextic. |
| Corollary 12 | [`BFGS.Ext.corollary12`](Book/Corollary_12.lean) | Convex Broyden updates and L-BFGS with any positive memory size realize the same iterates in both constructions. |

The [formalization map](docs/FORMALIZATION_MAP.md) covers Definition 1, Algorithm 1,
seven lemmas, two theorems and three corollaries. It records the precise scope
of the smooth cutoff and the restriction to nonterminating runs. Historical
discussion, open questions and unnumbered remarks are outside this scope.

## Build

Use the `v4.32.2` branch and its pinned Lean and Mathlib versions. Run these
commands from the repository's `ReasBook/` directory.

```sh
lake exe cache get
lake build BFGSMinimumQOrder_Liu_2026 BFGSMinimumQOrder_Implementation
lake env lean Papers/BFGSMinimumQOrder_Liu_2026/Paper.lean
```

Import `BFGSMinimumQOrder_Liu_2026` for the public results. [Book.lean](Book.lean)
follows the manuscript order. [ReasLib.lean](ReasLib.lean) collects the supporting
analysis and optimization modules. The project ID and public import are unchanged.
The [previous source](https://github.com/optpku/ReasBook/tree/8b8ff89e87f3c9dce536277023413c029f8aedb8/ReasBook/Papers/BFGSMinimumQOrder_Liu_2026)
uses the earlier manuscript's theorem numbers.

## Contributors

Yin Liu ([@Yin-LIU](https://github.com/Yin-LIU)) and
Chenyi Li ([@chenyili0818](https://github.com/chenyili0818)) contributed the
BFGS formalization. Zichen Wang ([@imathwy](https://github.com/imathwy))
contributed supporting lemmas.
See [code authorship](AUTHORSHIP.md) and [third-party notices](THIRD_PARTY_NOTICES.md).

## Verification

Both Lake targets build with `leanprover/lean4:v4.32.2` and Mathlib
[`905b958`](https://github.com/leanprover-community/mathlib4/tree/905b95818eb32af7874a58b427f50c1711a5e96c).
[Comparator accepted 11 of 11 targets](comparator-verification.md).
The checked project declarations depend only on `propext`, `Classical.choice`
and `Quot.sound`. The 21 linter warnings come from four unchanged upstream modules.

| Source measure | Count |
| --- | ---: |
| Lean files including the sibling entry point | 86 |
| Physical lines | 9,870 |
| Declarations counted by source keyword | 636 |
| Theorem and lemma proofs completed | 461 / 461 (100%) |
| Other declarations | 175 |
| `sorry` / `admit` | 0 / 0 |

These counts cover 24 manuscript modules, 57 supporting modules and five
entry points. The count of completed proofs concerns the listed Lean declarations.
The [map](docs/FORMALIZATION_MAP.md) describes the mathematical coverage.
