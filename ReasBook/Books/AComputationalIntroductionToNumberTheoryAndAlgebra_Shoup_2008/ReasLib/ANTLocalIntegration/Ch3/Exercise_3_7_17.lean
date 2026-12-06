/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost

/-!
# Exercise 3.7.17: computing the product of `k` integers in time `O (len n ^ 2)`

The source (Exercise 3.26) asks: given integers `n 0, …, n (k - 1)`, with each `n i > 1`, we can
compute the product `n := ∏ i, n i` in time `O (len n ^ 2)`, where `len` is the bit length of `n`.

The cost model recorded here is the *incremental* ("running total") algorithm: the factors are
attached one at a time to the accumulated product, and by the chapter's basic-arithmetic estimate
(Theorem 3.3 (ii)) each multiplication of an `a`-bit by a `b`-bit integer costs `O (len a · len b)`
single-digit steps. Hence building `n = ∏ i < k, n i` costs
`Σ j < k, len (n j) · len (∏ i < j, n i)` single-digit steps, which is what `productStepCount`
records. Because every running product `∏ i < j, n i` divides `n` and `len` is monotone on positive
integers, each term is at most `len n ^ 2`; the resulting `O (len n ^ 2)` estimate is stated as an
existential over one positive constant `C` (independently of the family and of `k`), so no claim
about the size of `C` is made. This is *not* the divide-and-conquer multiplication-tree bound of
Exercise 3.46; it concerns the incremental algorithm only.

The reusable cost data and core owner live in `Ch3.Exercise_3_7_17_ProductCost`: the product
`productOfInts n k`, the multiplication count `productMultiplications k`, the accumulated
running-total count `productStepCount n k`, the asymptotic-bound shape `productCostBound n k C`,
and the size/positivity lemmas they rest on.

This target file records the labeled source-facing entry of the item as two numbered, independent
clauses: `(1)` the product object `n := ∏ i < k, n i` is positive under the source's hypothesis
`n i > 1`, with its bit length read as `Nat.size`; and `(2)` the cost clause itself — the main
entry — asserting the `O (len n ^ 2)` estimate for the accumulated step count. The core owner of
that last clause is the foundation declaration `Nat.productCost_le`, which carries no `k ≥ 1`
hypothesis; the numbered entry `(2)` adds the standard nondegeneracy side condition `k ≥ 1` and
delegates to it. As in the rest of the chapter, `len a` is `Nat.size a`, the bit length, so
`O (len n ^ 2)` is `O (Nat.size n ^ 2)`.
-/


open Finset

public section

namespace Nat

/-- Exercise 3.7.17 (1) (product): the product computed by the source's algorithm is the finite
product `n := ∏ i < k, n i`, i.e. `productOfInts n k`. This records the object `n` of the
exercise, a positive integer because every factor satisfies `n i > 1`, so that its bit length
`len n` is the `Nat.size` of `productOfInts n k`. It delegates to the stored positivity lemma
`Nat.productOfInts_pos`. -/
theorem productOfInts_pos_of_mul (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    0 < productOfInts n k :=
  productOfInts_pos n k hn

/-- Exercise 3.7.17 (2) (cost): given integers `n 0, …, n (k - 1)` with each `n i > 1` (and the
standard nondegeneracy side condition `k ≥ 1`), the product `n := ∏ i < k, n i` can be computed in
time `O (len n ^ 2)`: the accumulated number of single-digit steps `productStepCount n k` — the sum
over `j < k` of the per-factor cost `len (n j) · len (∏ i < j, n i)` of attaching the factor `n j`
to the running total — is at most `C * len n ^ 2 = C * size n ^ 2` for some positive constant
`C : ℕ` independent of the family and of `k`. This is the main labeled entry of the item,
delegating to the core owner `Nat.productCost_le`. -/
theorem product_computable_in_quadratic_len_time (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, i < k → 1 < n i) (hk : 1 ≤ k) :
    ∃ C : ℕ, 0 < C ∧ productStepCount n k ≤ productCostBound n k C :=
  sorry

/-- A fixed program computes the whole product on actual serialized inputs in the source time. -/
theorem product_actual_RAM_quadratic :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ ns : List ℕ, (∀ n ∈ ns, 1 < n) →
        ANTLocal.IntRAM.ComputesWithin code (ns.map Int.ofNat) [(ns.prod : ℤ)]
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength (ns.prod : ℤ) : ℝ)^2) C d :=
  sorry

end Nat

-- Canonical anchors for this item: the finite product of the family, the bit length `len`, the
-- size bound of the individual factors, and the product size bound used as the cost ingredient.
#check Finset.prod
#check Nat.productOfInts
#check Nat.size
#check Nat.size_le
#check Nat.size_two_le_of_one_lt
#check Nat.productOfInts_pos
#check Nat.productOfInts_ne_zero
#check Nat.size_productOfInts_le_sum
#check Nat.productStepCount
#check Nat.productCostBound
#check Nat.productCost_le

end
