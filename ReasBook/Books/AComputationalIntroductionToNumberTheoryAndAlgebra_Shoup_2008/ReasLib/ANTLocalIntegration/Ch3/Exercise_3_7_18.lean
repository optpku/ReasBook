/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_18_ReductionCost

/-!
# Exercise 3.7.18: simultaneous modular reduction in time `O (len n ^ 2)`

The source (Exercise 3.27) asks: given integers `a, n 0, …, n (k - 1)`, with each `n i > 1`, where
`0 ≤ a < n := ∏ i, n i`, we can compute the tuple `(a mod n 0, …, a mod n (k - 1))` in time
`O (len n ^ 2)`, where `len` is the bit length of `n`. This is the sibling Exercise 3.26 with a
modular-reduction family added.

The reusable cost data and bounds live in `Ch3.Exercise_3_7_18_ReductionCost`: the residue map
`reductionFamily a n k`, the reduction count `reductionMultiplicity k`, the counted work
`reductionStepCount a n k`, the leading coefficient `reductionCostCoefficient k`, the exact bound
`reductionCostBound n k`, and the residue facts they rest on. The modulus `n := ∏ i, n i` is
`Nat.productOfInts n k` reused from `Ch3.Exercise_3_7_17_ProductCost`. This target file records the
labeled source-facing entry: the bits of the interface that write out the source's hypotheses
(`n i > 1`, `k ≥ 1`, `0 ≤ a < n`) and the single cost clause that is the content of the exercise.

As in the rest of the chapter, `len a` is `Nat.size a`, the bit length, so `O (len n ^ 2)` is
`O (Nat.size n ^ 2)`; the modulus is the product `∏ i < k, n i`.
-/


open Finset

public section

namespace Nat

/-- Exercise 3.7.18 (1): the source's side conditions on the modulus — each integer
satisfies `n i > 1` and there is at least one factor, `k ≥ 1` — pin down the nondegenerate case in
which the product `n := ∏ i < k, n i` has positive bit length `len n > 0`. This makes the bound
`reductionCostBound n k` take its literal form `(k + 1) * len n ^ 2`. -/
theorem modulus_pos_of_family (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) (hk : 1 ≤ k) :
    0 < productOfInts n k :=
  sorry

/-- Exercise 3.7.18 (2): given integers `a, n 0, …, n (k - 1)` with each `n i > 1` and `k ≥ 1`,
and with `0 ≤ a < n := ∏ i < k, n i`, the residue tuple `(a mod n 0, …, a mod n (k - 1))` can be
computed in time `O (len n ^ 2)`: the number of single-digit steps `reductionStepCount a n k` is at
most the explicit bound `reductionCostBound n k`, which in the nondegenerate case `len n > 0` is
`(k + 1) * len n ^ 2 = (k + 1) * size n ^ 2`. -/
theorem reduction_in_quadratic_len_time (a : ℕ) (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i)
    (hk : 1 ≤ k) (ha : a < productOfInts n k) :
    reductionStepCount a n k ≤ reductionCostBound n k :=
  sorry

/-- One actual finite program emits every remainder, with a uniform quadratic bound. -/
theorem remainderFamily_actual_RAM_quadratic :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ ns : List ℕ, (∀ n ∈ ns, 1 < n) → ∀ a : ℕ, a < ns.prod →
        ANTLocal.IntRAM.ComputesWithin code ((a : ℤ) :: ns.map Int.ofNat)
          ((ns.map (fun n ↦ a % n)).map Int.ofNat)
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength (ns.prod : ℤ) : ℝ)^2) C d :=
  sorry

end Nat

-- Canonical anchors for this item: the product modulus of the family (reused from Exercise 3.7.17),
-- the bit length `len`, the remainder operations defining the tuple entries, and the reduction-cost
-- data and bound owned by the reduction-cost foundation.
#check Finset.prod
#check Nat.productOfInts
#check Nat.productOfInts_pos
#check Nat.size
#check Nat.size_pos
#check Nat.size_le
#check Nat.mod_lt
#check Nat.mod_eq_of_lt
#check Nat.reductionFamily
#check Nat.reductionStepCount
#check Nat.reductionCostBound
#check Nat.reductionCost_le
#check Nat.residue_lt

end
