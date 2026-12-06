/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting `k`-element subsets with the binomial coefficient

For natural numbers `n` and `k`, the binomial coefficient `n.choose k` counts the `k`-element
subsets of an `n`-element set. Taking the standard `n`-element type `Fin n`, the number of
`k`-element subsets is the cardinality of the type of `k`-element finsets of `Fin n`.

Consequently `n.choose k` is itself a natural number, and it measures the size of a concrete finite
family of subsets.
-/

@[expose] public section

namespace Nat

/-- The binomial coefficient `n.choose k` equals the number of `k`-element subsets of an `n`-element
set, realized as the number of finsets of `Fin n` with `k` elements. -/
theorem choose_eq_card_finsets_fin (n k : ℕ) :
    Fintype.card { s : Finset (Fin n) // s.card = k } = Nat.choose n k :=
  sorry

end Nat
