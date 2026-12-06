/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost
public import Mathlib.Data.Nat.Size

/-!
# Bit-length bounds for the product of a finite family of positive naturals

This module is the reusable foundation for `Ch3/Exercise_3_7_16.lean` (source Exercise 3.25). The
source proves a two-sided estimate for the bit length `len` of a product of positive integers
`n 0, …, n (k - 1)`:

`Σ i, len (n i) - k ≤ len (∏ i, n i) ≤ Σ i, len (n i)`.

These are natural-number ingredients only: the chapter's bit length is `Int.bitLength`
(`Ch3/Definition_3_7_1.lean`), which agrees with `Nat.size` of the magnitude on nonzero integers,
so the integer statement in `Ch3/Exercise_3_7_16.lean` bridges to the lemmas below through
`Int.bitLength_eq_size_of_ne_zero'`. The family here is `n : ℕ → ℕ` restricted by `Finset.range k`,
with the product `Nat.productOfInts n k = ∏ i ∈ range k, n i`
(`Ch3/Exercise_3_7_17_ProductCost.lean`).

Both bounds are genuinely new (Mathlib owns `Nat.size`, `Nat.size_le`, `Nat.lt_size_self` and
`Nat.size_le_size` but contains no product-length inequality), so they are stable reusable size
ingredients for later cost items. Both are stated at the source's exact hypothesis strength: every
factor is a positive natural, `0 < n i`. The `1 < n i` form of the upper bound owned by
`Nat.size_productOfInts_le_sum` in `Ch3.Exercise_3_7_17_ProductCost` is strictly stronger and
therefore does not cover the case `n i = 1`.
-/

open Finset

public section

namespace Nat

/-- Source Exercise 3.25, lower bound: for positive naturals `n 0, …, n (k - 1)` the bit length of
the product loses at most one bit per factor,
`(∑ i ∈ range k, size (n i)) - k ≤ size (productOfInts n k)`.
This is the `Nat.size` ingredient of the integer lower bound of `Ch3.Exercise_3_7_16`; the
integer statement is the bridge through `Int.bitLength_eq_size_of_ne_zero'`. The subtraction is
`Nat` truncated subtraction, giving the correct value `0 ≤ 0` in the degenerate case `k = 0`. -/
theorem sum_sub_card_le_size_productOfInts (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, i < k → 0 < n i) :
    (∑ i ∈ range k, size (n i)) - k ≤ size (productOfInts n k) :=
  sorry

/-- Source Exercise 3.25, upper bound: for positive naturals `n 0, …, n (k - 1)` the bit length of
the product is at most the sum of the bit lengths of the factors,
`size (productOfInts n k) ≤ ∑ i ∈ range k, size (n i)`.
This is the natural ingredient of the integer upper bound of `Ch3.Exercise_3_7_16`; it is kept at
the source's `0 < n i` strength and so is distinct from the `1 < n i` result
`Nat.size_productOfInts_le_sum`. -/
theorem size_productOfInts_le_sum_of_pos (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, i < k → 0 < n i) :
    size (productOfInts n k) ≤ ∑ i ∈ range k, size (n i) :=
  sorry

end Nat

end
