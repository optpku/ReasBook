/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.Sharpness
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

open Polynomial

/- Equality after Remark 1.1. Assume the hypotheses of Theorem A and degree `s + 1`.
The directed distance from the roots of `p` to those of its
`s`-fold ordinary derivative is `2 * s / (s + 1)` exactly for nonzero scalar multiples
of `(X - C a) * (X + C a) ^ s` with `‖a‖ = 1`. -/
#check (Polynomial.rootExcess_eq_iff : ∀ (s : ℕ) (p : ℂ[X]), 0 < s →
    p.natDegree = s + 1 →
    p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 →
    (Metric.excess (p.rootSet ℂ) ((derivative^[s] p).rootSet ℂ) =
      2 * (s : ℝ) / ((s : ℝ) + 1) ↔
    ∃ c a : ℂ, c ≠ 0 ∧ ‖a‖ = 1 ∧
      p = C c * (X - C a) * (X + C a) ^ s))
