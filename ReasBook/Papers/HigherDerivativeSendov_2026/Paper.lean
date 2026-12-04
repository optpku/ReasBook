/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.Sendov.Sharpness_Distance
public import HigherDerivativeSendov_2026.Sendov.Main
public import HigherDerivativeSendov_2026.Sendov.Sharpness
public import HigherDerivativeSendov_2026.Sendov.SharpnessEquality
public import HigherDerivativeSendov_2026.Sendov.Section3.Conclusions
public import HigherDerivativeSendov_2026.Sendov.ConvexHull
public import HigherDerivativeSendov_2026.Sendov.Section4.PolynomialEquality
public import HigherDerivativeSendov_2026.Sendov.Section4.Conclusions

/-!
# Higher-derivative conjectures of Sendov

## Main results in manuscript order

Remark 1.1 recalls Sendov's normalization: the polynomial is monic and the closed unit disk
is the smallest disk containing its zeros. The two paragraphs following the remark give the
sharpness example and the equality classification in degree `s + 1`.

| Manuscript | Lean declaration |
| --- | --- |
| Theorem A | `Polynomial.rootExcess_le` |
| Sharpness example after Remark 1.1 | `Polynomial.sharpnessPolynomial_excess`, `Polynomial.sharpnessConstant_le` |
| Equality classification after Remark 1.1 (degree `s + 1`) | `Polynomial.rootExcess_eq_iff` |
| Theorem 1.2 | `Polynomial.existsRootNearDerivativeCombination` |
| Corollary 1.3 | `rootConvexHullExcess_le` |
| Theorem B | `Polynomial.rootExcess_le_two_div_sqrt_three`, `Polynomial.rootExcess_eq_two_div_sqrt_three_iff` |
| Theorem 1.4 | `Complex.enclosingRadius_ge_sqrt_three_div_two`, `Complex.enclosingRadius_eq_sqrt_three_div_two_iff` |

## Proofs

* §2.1. The reduction of Theorem A is in `Polynomial.existsRootNearIterateDerivative`.
  Its first-derivative case uses `Sendov.Classical.sendov`.
* §2.2. The reduction of Theorem B is in `HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.Quartic`.
* §3. The proof of Theorem 1.2 is in `HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.WeightedDerivative`.
* §4. The proof of Theorem 1.4 is in `HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.FourPointRadius`.
-/
