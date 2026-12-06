/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost

set_option linter.unusedVariables false

/-!
# Cost data for simultaneous modular reduction of one integer

This module is the reusable foundation for `Ch3/Exercise_3_7_18.lean` (source Exercise 3.27). The
source works with integers `a, n 0, …, n (k - 1)`, each `n i > 1`, with `0 ≤ a < n := ∏ i, n i`,
and asserts that the residue tuple `(a mod n 0, …, a mod n (k - 1))` can be computed in time
`O (len n ^ 2)`. As elsewhere in the chapter `len` is the bit length, so for `ℕ` it is `Nat.size`,
and the modulus `n = ∏ i < k, n i` is `Nat.productOfInts n k` reused from
`Ch3.Exercise_3_7_17_ProductCost`.

The primitive data owner here is the residue map `reductionFamily a n k`, the source's tuple written
as the function `i ↦ a % n i`. The remaining declarations record the reduction multiplicity, the
counted single-digit work of the reduction pass, the exact right-hand side of the `O (len n ^ 2)`
bound, and the residue facts. The numeric data is deterministic and depends on nothing but
`Nat.mod`, `Finset.range`, and the input family; the bounds and residue facts are `Prop`-valued and
their proof bodies may remain deferred.
-/

open Finset

public section

namespace Nat

/-- The source's residue tuple `(a mod n 0, …, a mod n (k - 1))` written as the function
`i ↦ a % n i`, so that the entry at index `i` is the residue of `a` modulo the `i`-th factor. This
is the observable data computed by the exercise. -/
def reductionFamily (a : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  fun i ↦ a % n i

/-- The defining equation of the residue map: the entry at index `i` of the source's tuple is
`a % n i`. -/
theorem reductionFamily_apply (a : ℕ) (n : ℕ → ℕ) (k i : ℕ) :
    reductionFamily a n k i = a % n i :=
  sorry

/-- Each residue `a % n i` is a proper remainder, strictly below its modulus `n i`. This is the
bounded-residue fact making every entry of the tuple a valid representative. -/
theorem residue_lt (a : ℕ) (n : ℕ → ℕ) (k : ℕ) (i : ℕ) (hn : 0 < n i) :
    reductionFamily a n k i < n i :=
  sorry

/-- Each residue `a % n i` is congruent to `a` modulo `n i`, the canonical-law view of the source's
tuple entries. -/
theorem residue_modEq (a : ℕ) (n : ℕ → ℕ) (k : ℕ) (i : ℕ) :
    Nat.ModEq (n i) (reductionFamily a n k i) a :=
  sorry

/-- Degenerate case of the residue map: when `a` is already smaller than the modulus `n i`, the
residue `a % n i` is `a` itself. In particular, when `a < n := ∏ i, n i` and `k = 1` the sole entry
recovers `a`. -/
theorem reductionFamily_eq_of_lt (a : ℕ) (n : ℕ → ℕ) (k : ℕ) (i : ℕ) (h : a < n i) :
    reductionFamily a n k i = a :=
  sorry

/-- The number of modular reductions performed by the exercise's algorithm: one for each of the `k`
factors `n 0, …, n (k - 1)`. This is the multiplicity factor of the work count. -/
def reductionMultiplicity (k : ℕ) : ℕ :=
  k

/-- The counted single-digit work of the reduction pass, `k` reductions each costing
`len n = size (∏ i < k, n i)` steps in the chapter's model `M (ℓ) = ℓ ^ 2` for the reduction of an
`a < n`, giving `reductionMultiplicity k * size (productOfInts n k)`. This is the numerator
compared against the source's `O (len n ^ 2)` right-hand side. -/
def reductionStepCount (a : ℕ) (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  reductionMultiplicity k * size (productOfInts n k)

/-- The leading coefficient of the source's `O (len n ^ 2)` statement, chosen uniformly as `k + 1`
as in the sibling Exercise 3.26. -/
def reductionCostCoefficient (k : ℕ) : ℕ :=
  k + 1

/-- The exact right-hand side of the source's `O (len n ^ 2)` bound, the explicit polynomial
`(k + 1) * len (∏ i < k, n i) ^ 2 = (k + 1) * size (∏ i, n i) ^ 2`, evaluated on the family `n`
and the length `k`. -/
def reductionCostBound (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  reductionCostCoefficient k * size (productOfInts n k) ^ 2

/-- The source's Exercise 3.27 cost clause with its exact leading coefficient: for a family
`n : ℕ → ℕ` with every factor `n i > 1` (`i < k`), the `k` modular reductions that produce the
residue tuple `(a mod n i)` cost at most `(k + 1) * len n ^ 2` single-digit steps, i.e.
`reductionStepCount a n k ≤ reductionCostBound n k`. This is `O (len n ^ 2)` made explicit with the
constant `k + 1` computed by `reductionCostCoefficient`. -/
theorem reductionCost_le (a : ℕ) (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    reductionStepCount a n k ≤ reductionCostBound n k :=
  sorry

end Nat

end
