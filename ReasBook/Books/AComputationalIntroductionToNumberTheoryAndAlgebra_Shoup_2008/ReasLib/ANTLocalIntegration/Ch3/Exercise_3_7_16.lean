/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_16_ProdSizeBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost

/-!
# Exercise 3.7.16: bit-length bounds for a product of positive integers

The source (Exercise 3.25) asks: for positive integers `n 0, …, n (k - 1)`, show that
`∑ i, len (n i) - k ≤ len (∏ i, n i) ≤ ∑ i, len (n i)`, where `len` is the chapter's bit
length `Int.bitLength a := max 1 a.natAbs.size` (`Ch3/Definition_3_7_1.lean`).

The family is carried as `n : ℕ → ℤ` over the index range `Finset.range k`, the
integer product is `∏ i ∈ range k, n i`, and the source's "positive integers" is the hypothesis
`0 < n i` for every `i < k`; it is kept at exactly this strength in both halves.

The displayed chain is a conjunction of two independent inequalities, so it is split atomically:
`Exercise 3.7.16 (0)` the lower bound and `Exercise 3.7.16 (1)` the upper bound. Both halves
hold for every `k`, including `k = 0`: the subtraction is truncated `Nat` subtraction, and the
degenerate case still satisfies both inequalities.

Both halves are statements about the chapter's `len = Int.bitLength`. Their reusable computational
ingredients live in `Ch3/Exercise_3_7_16_ProdSizeBound.lean` at the source's exact `0 < n i`
strength: the natural lower bound `Nat.sum_sub_card_le_size_productOfInts` and the natural upper
bound `Nat.size_productOfInts_le_sum_of_pos`. The integer halves are not direct corollaries of
those `Nat.size` facts: `Int.bitLength` is `max 1 ·.natAbs.size`, so each `bitLength (n i)` is
`size (n i) + 1` for a nonzero factor. Nor does the upper bound follow from
`Nat.size_productOfInts_le_sum`, whose hypothesis `1 < n i` is strictly stronger than the source's
`0 < n i`: a factor `1` has `bitLength 1 = 1 > size 1 = 0`.
-/

open Finset

public section

namespace Int

/-- Exercise 3.7.16 (0): for the family `n` restricted to `i < k` with `0 < n i`, the bit
length of the product loses at most one bit per factor,
`(∑ i ∈ range k, bitLength (n i)) - k ≤ bitLength (∏ i ∈ range k, n i)`, i.e.
`Σ i, len (n i) - k ≤ len (∏ i, n i)` with `len = Int.bitLength`, under `0 < n i` for `i < k`.
The subtraction is `Nat` truncated subtraction; at `k = 0` the sum is `0` and
`bitLength (∏ i ∈ range 0, n i) = bitLength 1 = 1`, so the bound is `0 ≤ 1`. -/
theorem sum_sub_card_le_bitLength_prod_of_pos (n : ℕ → ℤ) (k : ℕ)
    (hn : ∀ i, i < k → 0 < n i) :
    (∑ i ∈ range k, bitLength (n i)) - k ≤ bitLength (∏ i ∈ range k, n i) :=
  sorry

/-- Exercise 3.7.16 (1): for the family `n` restricted to `i < k` with `0 < n i`, the bit
length of the product is at most the sum of the bit lengths of the factors,
`bitLength (∏ i ∈ range k, n i) ≤ ∑ i ∈ range k, bitLength (n i)`, i.e.
`len (∏ i, n i) ≤ Σ i, len (n i)` with `len = Int.bitLength`, under `0 < n i` for `i < k`.
The "positive integers" hypothesis is kept at exactly the source's strength, so this does not
reduce to the `1 < n i` owner `Nat.size_productOfInts_le_sum` and needs its own argument. -/
theorem bitLength_prod_le_sum_of_pos (n : ℕ → ℤ) (k : ℕ) (hk : 0 < k)
    (hn : ∀ i, i < k → 0 < n i) :
    bitLength (∏ i ∈ range k, n i) ≤ ∑ i ∈ range k, bitLength (n i) :=
  sorry

end Int

-- Canonical anchors for this item: the chapter's bit length `len`, its `size ↔ 2 ^ ·` API, and
-- the `Nat` product owners (the `1 < n i` upper-bound owner does not give the labeled clauses).
#check Int.bitLength
#check Int.bitLength_eq_size_of_ne_zero'
#check Nat.size
#check Nat.size_le
#check Nat.lt_size_self
#check Nat.size_le_size
#check Nat.productOfInts
#check Nat.sum_sub_card_le_size_productOfInts
#check Nat.size_productOfInts_le_sum
#check Nat.size_productOfInts_le_sum_of_pos

end
