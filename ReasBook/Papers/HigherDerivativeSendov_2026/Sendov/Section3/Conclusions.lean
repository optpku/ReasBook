/-
Authors: Chengliang Tan
Released under Apache 2.0 license as described in the file LICENSE.
Formalization tool: Quokka.
-/
module

public import HigherDerivativeSendov_2026.ReasLib.Analysis.Complex.Polynomial.WeightedDerivative

@[expose] public section

open Polynomial

/- Theorem 1.2. If `s ≥ 2` and `g` has positive degree `r` with all its zeros in
the closed unit disk, then for every `a` in that disk the polynomial
`(X - C a) * derivative g + C (s : ℂ) * g` has a zero `ζ` satisfying
`‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1)`. -/
#check (Polynomial.existsRootNearDerivativeCombination :
    ∀ (s r : ℕ) (g : ℂ[X]) (a : ℂ)
    (hs : 2 ≤ s) (hr : 0 < r) (hdegree : g.natDegree = r)
    (hroots : g.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (ha : ‖a‖ ≤ 1),
    ∃ ζ : ℂ, ((X - C a) * derivative g + C (s : ℂ) * g).IsRoot ζ ∧
      ‖a - ζ‖ ≤ 2 * (s : ℝ) / ((s : ℝ) + 1))
