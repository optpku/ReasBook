/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_19_CofactorCost

/-!
# Exercise 3.7.19: computing the cofactor tuple in time `O (len n ^ 2)`

The source (Exercise 3.28) asks: given integers `n 0, …, n (k - 1)`, with each `n i > 1`, we can
compute `(n / n 0, …, n / n (k - 1))`, where `n := ∏ i, n i`, in time `O (len n ^ 2)`, where
`len` is the bit length of Definition 3.1 (`len 0 = 1`, `len a = Nat.size a` for `a ≠ 0`).

The reusable data and bounds live in `Ch3.Exercise_3_7_19_CofactorCost`: the cofactor tuple
`cofactorFamily n k` (`i ↦ n / n i`), its exact quotient identity `cofactorFamily_mul_eq`, the
chapter's `len` owner `bitLength`, the counted division pass `divisionStepCount n k`, the counted
work `cofactorWork n k = productStepCount n k + divisionStepCount n k`, and the counted cost bound.
The total product `n := ∏ i < k, n i` is `Nat.productOfInts n k`, reused from
`Ch3.Exercise_3_7_17_ProductCost`. The tuple and the work are plain defs, so no proof field is
carried by the algorithm data.

The main entry is `(1)` the cost clause about that computation: under the source's `n i > 1` and
at least one factor `k ≥ 1`, producing `(n / n 0, …, n / n (k - 1))` costs at most
`(2 * k + 1) * len n ^ 2` counted single-digit steps, the chapter's counted `O (len n ^ 2)`
estimate with the constant `Nat.cofactorCostCoefficient k` of the two phases. Entry `(2)` records the slot arithmetic of the division pass, `k`
divisions each with quotient no longer than `n`.
-/


open Finset

public section

namespace Nat

/-- Exercise 3.7.19 (1): given integers `n 0, …, n (k - 1)`, `k ≥ 1`, with each `n i > 1`, the
cofactor tuple `(n / n 0, …, n / n (k - 1))`, where `n := ∏ i < k, n i`, can be computed in time
`O (len n ^ 2)`: the explicit cofactor computation produces the tuple `cofactorFamily n k`
(`i ↦ n / n i`) at the counted single-digit work `cofactorWork n k` — the `k` multiplications
building `n` plus the `k` exact divisions producing the tuple — which is at most the explicit
bound `(2 * k + 1) * len n ^ 2 = cofactorCostBound n k`, with `len = Nat.bitLength`. This is the main labeled entry of the
item, delegating to the core owner `Nat.cofactorCost_le`. -/
theorem cofactor_computable_in_quadratic_len_time (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, i < k → 1 < n i) (hk : 1 ≤ k) :
    cofactorWork n k ≤ cofactorCostBound n k :=
  sorry

/-- Exercise 3.7.19 (2): the division pass of the same algorithm costs at most `k * len n ^ 2`
single-digit steps, one division per factor with quotient of length at most `len n`, so that the
tuple computation stays `O (len n ^ 2)` also when measured against the divisor slots of the total
product. -/
theorem cofactor_division_in_quadratic_len_time (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, i < k → 1 < n i) :
    divisionStepCount n k ≤ k * size (productOfInts n k) ^ 2 :=
  sorry

/-- Exercise 3.7.19: the cofactor tuple entries are exact quotients of the total product under the
source's `n i > 1` hypotheses, so the computed data is `(n / n 0, …, n / n (k - 1))`. -/
theorem cofactor_exact_division (n : ℕ → ℕ) (k i : ℕ) (hn : ∀ i, i < k → 1 < n i)
    (hi : i < k) :
    n i * cofactorFamily n k i = productOfInts n k :=
  sorry

/-- Uniform quadratic time for the requested cofactor list on actual serialized inputs. -/
theorem cofactorFamily_actual_RAM_quadratic :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ ns : List ℕ, (∀ n ∈ ns, 1 < n) →
        ANTLocal.IntRAM.ComputesWithin code (ns.map Int.ofNat)
          ((ns.map (fun n ↦ ns.prod / n)).map Int.ofNat)
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength (ns.prod : ℤ) : ℝ)^2) C d :=
  sorry

end Nat

-- Canonical anchors for this item: the total product of the family, the bit length `len`, the
-- cofactor tuple and the cofactor-cost data and bound owned by the cofactor-cost foundation.
#check Finset.prod
#check Nat.productOfInts
#check Nat.size
#check Nat.bitLength
#check Nat.bitLength_eq_size_of_pos
#check Nat.productStepCount
#check Nat.productCostBound
#check Nat.cofactorFamily
#check Nat.cofactorFamily_apply
#check Nat.cofactorFamily_spec
#check Nat.cofactorFamily_mul_eq
#check Nat.divisionStepCount
#check Nat.cofactorWork
#check Nat.cofactorCostCoefficient
#check Nat.cofactorCostBound
#check Nat.cofactorCost_le
#check Nat.cofactorCost_le_sizeBound

end
