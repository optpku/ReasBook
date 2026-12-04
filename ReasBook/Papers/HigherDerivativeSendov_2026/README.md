# Higher-derivative conjectures of Sendov

Mukhiddin Ismoilov, Zhiqiang Li, Karim Rakhimov, and Chengliang Tan (2026).

[Open the source on `v4.32.0`](https://github.com/optpku/ReasBook/tree/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/) · [Paper.lean](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/Paper.lean)

Chengliang Tan formalized the higher-derivative estimates with Quokka.
The development includes the sharpness example, the equality classification in
degree `s + 1`, the convex-hull corollary and the sharp quartic bound with its
equality cases. The first-derivative case uses Terence Tao’s Lean proof of the
classical theorem. The [source README](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/README.md)
describes proof coverage and how to check the project.

The [proof DAG](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/theorem-map/overview.svg) shows the main reductions. The source project also includes
interactive maps of the paper results and all Lean declarations.

ReasBook’s Comparator SDK accepted ten paper declarations, covering Theorems A,
B, 1.2 and 1.4, Corollary 1.3, and the sharpness and equality results. The
Lean 4.32.0 default kernel replayed their proofs with only `propext`,
`Classical.choice` and `Quot.sound` permitted.
[Verification log](https://github.com/czdg7tg2jk-crypto/ReasBook/actions/runs/46841110530/job/143321663481) · [Verification scope and reproduction](https://github.com/optpku/ReasBook/blob/v4.32.0/ReasBook/Papers/HigherDerivativeSendov_2026/README.md#comparator-verification)
