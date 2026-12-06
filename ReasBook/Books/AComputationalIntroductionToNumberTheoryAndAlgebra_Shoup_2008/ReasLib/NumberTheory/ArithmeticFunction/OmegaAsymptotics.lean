/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotics of the number of distinct prime factors

The number of distinct primes dividing `n`, the arithmetic function
`ArithmeticFunction.cardDistinctFactors`, grows at most like `log n / log log n`:
`ω(n) = O(log n / log log n)` as `n → ∞`. This module records that asymptotic order along
`Filter.atTop` on `ℕ` together with its equivalent explicit-constant form.

The estimate is a weak form of the Hardy–Ramanujan bound, obtained here from the trivial
comparison `ω(n) ≤ log₂ n` together with an upper bound for `log₂` by `log / log log`. That
input is used only in the proofs and is therefore not a hypothesis of any statement below.
-/

@[expose] public section

open Filter

open scoped ArithmeticFunction.omega

namespace ArithmeticFunction

/-- The number of distinct prime factors satisfies `ω(n) = O(log n / log log n)` as
`n → ∞`, i.e. `(fun n ↦ (ω n : ℝ)) =O[atTop] (fun n ↦ log n / log (log n))`. -/
theorem cardDistinctFactors_isBigO :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ ((cardDistinctFactors n : ℕ) : ℝ))
      (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) :=
  sorry

/-- Explicit-constant form of the bound on the number of distinct prime factors: there is a
positive real constant `C` with `ω(n) ≤ C · log n / log log n` for all sufficiently large
`n`. -/
theorem cardDistinctFactors_isBigOWith :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun n : ℕ ↦ ((cardDistinctFactors n : ℕ) : ℝ))
        (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) :=
  sorry

end ArithmeticFunction
