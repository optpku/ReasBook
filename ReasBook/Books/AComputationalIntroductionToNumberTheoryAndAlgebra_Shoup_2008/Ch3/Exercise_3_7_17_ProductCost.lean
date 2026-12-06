/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Size

/-!
# Cost data for computing the product of a finite family of integers

This module is the reusable foundation for `Ch3/Exercise_3_7_17.lean` (source Exercise 3.26). The
source works with a finite family of integers `n i > 1` and the product `n = ∏ i, n i`, and with
`len` denoting the bit length. For `ℕ` the bit length is exactly `Nat.size`, so `len (n i)`
is `Nat.size (n i)` and `len n` is `Nat.size (∏ i, n i)`.

The source computes the product by an *incremental* ("running total") algorithm: the factors are
attached one at a time to an accumulated product, and by the chapter's basic-arithmetic estimate
(Theorem 3.3 (ii)) each multiplication of an `a`-bit by a `b`-bit integer costs `O (len a · len b)`
single-digit steps. Hence building `n = ∏ i < k, n i` costs
`Σ j < k, len (n j) · len (∏ i < j, n i)`, the `j`-th term being the cost of multiplying the
running product `∏ i < j, n i` by the next factor `n j`. Under the family hypothesis `n i > 1`,
`len (∏ i < j, n i) ≤ len n` for `j < k`, since `∏ i < j, n i` divides `n` and `len` is monotone
on positive integers; with `len (n j) ≤ len n` the accumulated cost is thus `O (len n ^ 2)` with a
constant independent of the family and of `k`.

The primitive data owners here are the product itself, `productOfInts`, the number of
multiplications, `productMultiplications`, and the exact accumulated running-total count
`productStepCount`. The cost bound is stated as a `Prop`-valued predicate whose proof body may
remain deferred; the numeric data it is about is deterministic and depends on nothing but
`Finset.range` and the input family.
-/

open Finset

public section

namespace Nat

/-- The product `∏ i < k, n i` of the finite family `n : ℕ → ℕ` over the index range
`Finset.range k`, i.e. the source's `n := ∏ i nᵢ` for the first `k` indices. -/
def productOfInts (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ range k, n i

/-- The source's incremental product algorithm attaches each of the `k` factors
`n 0, …, n (k - 1)` to the running total by exactly one binary multiplication, so it performs `k`
multiplications in total. This is the multiplication count entering the accumulated cost. -/
def productMultiplications (k : ℕ) : ℕ :=
  k

/-- The accumulated single-digit work of the source's incremental multiplication of the family
`n 0, …, n (k - 1)`: for each `j < k` the running product `∏ i < j, n i` is multiplied by the
next factor `n j`, and by the chapter's basic-arithmetic estimate (Theorem 3.3 (ii)) that
multiplication costs `len (n j) · len (∏ i < j, n i)` single-digit steps. Thus
`productStepCount n k = Σ j ∈ range k, size (n j) * size (∏ i ∈ range j, n i)`, with the
`j = 0` term being the multiplication of the empty running product `1` by `n 0`. This is the
numerator compared against the source's `O (len n ^ 2)` right-hand side. -/
def productStepCount (n : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, size (n j) * size (∏ i ∈ range j, n i)

/-- The shape of the source's `O (len n ^ 2)` right-hand side: `C * len (∏ i < k, n i) ^ 2`, i.e.
`C * size (productOfInts n k) ^ 2`. The constant `C` is an explicit parameter, so the asymptotic
bound below is recorded as an existential over one family-independent constant. -/
def productCostBound (n : ℕ → ℕ) (k C : ℕ) : ℕ :=
  C * size (productOfInts n k) ^ 2

/-- The product `∏ i < k, n i` is positive when each factor `n i > 1` for `i < k`, so the running
total of the source's algorithm never vanishes. This is the well-definedness condition making
`len n = Nat.size n` meaningful as a length. -/
theorem productOfInts_pos (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    0 < productOfInts n k :=
  sorry

/-- Each factor `n i > 1` has `len (n i) ≥ 2`, in the `Nat.size` reading of `len`. This is the
digit-length lower bound behind the size bound. -/
theorem size_two_le_of_one_lt {m : ℕ} (hm : 1 < m) : 2 ≤ size m :=
  sorry

/-- The bit length of the product is at most the sum of the bit lengths of its factors,
`len (∏ i < k, n i) ≤ ∑ i < k, len (n i)`. This is the source's Exercise 3.25 inequality
`len (∏ i nᵢ) ≤ ∑ i len (nᵢ)`, and it is the size ingredient of the `O (len n ^ 2)` bound
that bounds each running product `∏ i < j, n i` by `len n`. -/
theorem size_productOfInts_le_sum (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    size (productOfInts n k) ≤ ∑ i ∈ range k, size (n i) :=
  sorry

/-- The product `∏ i < k, n i` is nonzero when each factor `n i > 1`. Companion well-definedness
normal form of `productOfInts_pos` for use in later `Nat.size` arguments. -/
theorem productOfInts_ne_zero (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    productOfInts n k ≠ 0 :=
  sorry

/-- The source's Exercise 3.26 cost clause in its asymptotic form `O (len n ^ 2)`: for a family
`n : ℕ → ℕ` with every factor `n i > 1` (`i < k`), the accumulated running-total cost
`productStepCount n k = Σ j < k, len (n j) · len (∏ i < j, n i)` of the incremental algorithm is
bounded by `C * len n ^ 2` for a single positive constant `C` independent of the family and of `k`,
i.e. `productStepCount n k ≤ productCostBound n k C`. -/
theorem productCost_le (n : ℕ → ℕ) (k : ℕ) (hn : ∀ i, i < k → 1 < n i) :
    ∃ C : ℕ, 0 < C ∧ productStepCount n k ≤ productCostBound n k C :=
  sorry

end Nat

end
