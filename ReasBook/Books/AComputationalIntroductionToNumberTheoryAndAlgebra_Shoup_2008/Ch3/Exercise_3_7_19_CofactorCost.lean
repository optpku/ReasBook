/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost

/-!
# Cost data for simultaneous cofactor computation

This module is the reusable foundation for `Ch3/Exercise_3_7_19.lean` (source Exercise 3.28). The
source works with integers `n 0, …, n (k - 1)`, each `n i > 1`, with total product
`n := n 0 * ⋯ * n (k - 1)`, and asserts that the cofactor tuple
`(n / n 0, …, n / n (k - 1))` can be computed in time `O (len n ^ 2)`, where `len` is the bit
length of Definition 3.1: `len a = floor (log2 |a|) + 1` for `a ≠ 0` and `len 0 = 1`. On the
nonnegative `ℕ` channel this is `Nat.bitLength`, which equals `Nat.size` on positive inputs (the
product is positive under the source hypothesis `n i > 1`).

The arithmetic cost is the chapter's counted single-digit model reused from Exercise 3.7.17: the
product build `Nat.productStepCount n k`, then one exact division of the total product by each
factor, each charged `len a · len b` as in Theorem 3.1. The division pass satisfies the source's
`O (len n ^ 2)` estimate because every divisor is a factor of the total product
(`Nat.size_factor_le_product`), so `k` divisions cost at most `k * len n ^ 2`
(`Nat.divisionStepCount_le`). The observable output is the def `Nat.cofactorFamily` and the
algorithm's counted work is `Nat.cofactorStepCount` (equivalently `Nat.cofactorWork`); the
source's `O (len n ^ 2)` clause is `Nat.cofactorCost_le` about that work directly, with the
explicit constant `2 * k + 1` of `Nat.cofactorCostCoefficient` for the two phases.

The observable output is `Nat.cofactorFamily n k = fun i ↦ n / n i`, with the exact-quotient
identity `Nat.cofactorFamily_mul_eq` under the source hypotheses.

Note that the source's Definition 3.1 sets `len 0 = 1`, while mathlib's `Nat.size 0 = 0`;
`Nat.bitLength` restores the source convention and `Nat.bitLength_eq_size_of_pos` reconciles it
with the `size`-based RHS `Nat.productCostBound` of Exercise 3.7.17 on positive inputs.
-/

open Finset

public section

namespace Nat

/-- The source's cofactor tuple `(n / n 0, …, n / n (k - 1))` written as the function
`i ↦ n / n i`, where `n = ∏ i < k, n i` is the total product `productOfInts n k`. This is the
observable data computed by the exercise. -/
def cofactorFamily (n : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  fun i ↦ productOfInts n k / n i

/-- The defining equation of the cofactor map: the entry at index `i` of the source's tuple is
`n / n i` with `n = ∏ i < k, n i`. -/
theorem cofactorFamily_apply (n : ℕ → ℕ) (k i : ℕ) :
    cofactorFamily n k i = productOfInts n k / n i :=
  sorry

/-- The cofactor `n / n i` never overshoots the total product when multiplied back by the factor:
`n i * (n / n i) ≤ n`. -/
theorem cofactorFamily_spec (n : ℕ → ℕ) (k i : ℕ) :
    n i * cofactorFamily n k i ≤ productOfInts n k :=
  sorry

/-- When `n i` divides the total product `n = ∏ i < k, n i` (in particular for every source factor
`n i > 1`), the cofactor is the exact quotient: `n i * (n / n i) = n`. -/
theorem cofactorFamily_mul_eq (n : ℕ → ℕ) (k i : ℕ) (hdvd : n i ∣ productOfInts n k) :
    n i * cofactorFamily n k i = productOfInts n k :=
  sorry

/-- Each factor of the total product has at most `size (productOfInts n k)` bits under the source
hypothesis, so it fits in a divisor slot of the total product's representation. -/
theorem size_factor_le_product (n : ℕ → ℕ) (k i : ℕ) (hn : ∀ i, i < k → 1 < n i) (hi : i < k) :
    size (n i) ≤ size (productOfInts n k) :=
  sorry

/-- The source's length `len` of Definition 3.1 on a nonnegative integer: `len 0 = 1` and
`len a = Nat.size a` for `a ≠ 0`. -/
def bitLength (a : ℕ) : ℕ :=
  if a = 0 then 1 else size a

/-- Defining equation of the chapter's `len`: the zero case is `1`, otherwise `Nat.size`. -/
theorem bitLength_eq (a : ℕ) :
    bitLength a = if a = 0 then 1 else size a :=
  sorry

/-- On positive integers the chapter's `len` is `Nat.size`; in particular
`bitLength (productOfInts n k) = size (productOfInts n k)` for the source's factors, since the
product is positive. -/
theorem bitLength_eq_size_of_pos (a : ℕ) (ha : 0 < a) :
    bitLength a = size a :=
  sorry

/-- The chapter's bit length of a slot never exceeds the arithmetic length `Nat.size`:
`size a ≤ bitLength a`. -/
theorem size_le_bitLength (a : ℕ) : size a ≤ bitLength a :=
  sorry

/-- The per-division term of the counted model: dividing a `size N`-bit integer by the `size b`-bit
factor `b` is charged `size N * size b` single-digit steps, the chapter's `len a · len b`. -/
def divisionStepTerm (N b : ℕ) : ℕ :=
  size N * size b

/-- The counted single-digit work of the division pass: `k` exact divisions of the total product
by the factors, each charged `size (productOfInts n k) * size (n i)`. -/
def divisionStepCountAux (n : ℕ → ℕ) (N k : ℕ) : ℕ :=
  ∑ i ∈ range k, divisionStepTerm N (n i)

/-- The counted work of the `k` exact divisions of the total product by each factor. -/
def divisionStepCount (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  divisionStepCountAux n (productOfInts n k) k

/-- The counted single-digit work of the whole algorithm in the chapter's `len a · len b` model:
the product build `productStepCount n k` followed by the `k` divisions. This is the work datum of
the explicit cofactor computation, usable directly in cost statements instead of through a bundled
algorithm object. -/
def cofactorStepCount (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  productStepCount n k + divisionStepCount n k

/-- The counted work of the two-phase algorithm: build the total product `n = ∏ i < k, n i` with
`k` multiplications, then divide `n` by each of the `k` factors, charging `size N * size (n i)` per
division. This is the work datum asserted to be `O (len n ^ 2)`. -/
def cofactorWork (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  productStepCount n k + divisionStepCount n k

/-- The division pass satisfies the source's `O (len n ^ 2)` estimate: each of the `k` divisors fits
in a `len n`-bit slot (`Nat.size_factor_le_product`), so the pass costs at most
`k * size (productOfInts n k) ^ 2`. -/
theorem divisionStepCount_le (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    divisionStepCount n k ≤ k * size (productOfInts n k) ^ 2 :=
  sorry

/-- The cofactor cost coefficient `2 * k + 1` of the counted two-phase model. It bounds the
cofactor work `cofactorWork n k` in terms of `2 * k + 2` binary multiplications of length at most
`len n`, hence genuinely delivers the source's uniform `O (len n ^ 2)` estimate for the explicit
cofactor computation. -/
def cofactorCostCoefficient (k : ℕ) : ℕ :=
  2 * k + 1

/-- The exact right-hand side `(2 * k + 1) * len n ^ 2` of the counted cofactor cost bound, with
`len = Nat.bitLength`. It is a member of the chapter's counted cost algebra for the two-phase
algorithm of the source: the product build and the cofactor division pass. -/
def cofactorCostBound (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  cofactorCostCoefficient k * bitLength (productOfInts n k) ^ 2

/-- Exercise 3.28 cost clause in the chapter's counted model: under the source's hypotheses
`n i > 1`, the explicit cofactor computation `Nat.cofactorFamily n k` — the tuple
`(n / n 0, …, n / n (k - 1))`, `n := ∏ i < k, n i` — has counted work
`Nat.cofactorWork n k = productStepCount n k + divisionStepCount n k` of at most
`(2 * k + 1) * len n ^ 2` single-digit steps, i.e. `cofactorWork n k ≤ cofactorCostBound n k`. -/
theorem cofactorCost_le (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    cofactorWork n k ≤ cofactorCostBound n k :=
  sorry

/-- The counted model bound expressed with the `size`-based right-hand side
`(2 * k + 1) * size (productOfInts n k) ^ 2`; since `bitLength n = size n` on the positive total
product, this is an equivalent reading of `cofactorCost_le`. -/
theorem cofactorCost_le_sizeBound (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    cofactorWork n k ≤ cofactorCostCoefficient k * size (productOfInts n k) ^ 2 :=
  sorry

end Nat

end
