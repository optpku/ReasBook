/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.FourPointRadius

@[expose] public section

/- Theorem 1.4 (bound). The norm bound on `λ` and the two symmetric-sum identities
force the enclosing radius of `{0, w2, w3, w4}` to be at least `Real.sqrt 3 / 2`.
The points may repeat. -/
#check (Complex.enclosingRadius_ge_sqrt_three_div_two :
  ∀ (lam w2 w3 w4 : ℂ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w2 + w3 + w4 = 2 * (1 + lam))
    (hpair : w2 * w3 + w2 * w4 + w3 * w4 = 6 * lam),
    Real.sqrt 3 / 2 ≤ Metric.enclosingRadius {0, w2, w3, w4})

/- Theorem 1.4 (equality). Under the same hypotheses, the enclosing radius equals
`Real.sqrt 3 / 2` exactly when `λ = 1` and the triple product has one of the
two specified complex values. The points may repeat. -/
#check (Complex.enclosingRadius_eq_sqrt_three_div_two_iff :
  ∀ (lam w2 w3 w4 : ℂ)
    (hnorm : 1 ≤ ‖lam‖) (hsum : w2 + w3 + w4 = 2 * (1 + lam))
    (hpair : w2 * w3 + w2 * w4 + w3 * w4 = 6 * lam),
    Metric.enclosingRadius {0, w2, w3, w4} = Real.sqrt 3 / 2 ↔
      lam = 1 ∧
        (w2 * w3 * w4 = (88 + 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27 ∨
         w2 * w3 * w4 = (88 - 4 * (Real.sqrt 2 : ℂ) * Complex.I) / 27))
