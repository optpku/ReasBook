/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_17_ProductCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_7_ProductTree

/-!
# Exercise 3.9.7: a divide-and-conquer product algorithm

The source (printed as "Exercise 3.46") asks for an algorithm computing the product
`n := ∏ i < k, n i` of the finite family of Exercise 3.26 (Exercise 3.9.17, every factor
`n i > 1`) in running time `O (M (len n) * len k)`, where `M` is the well-behaved multiplication
cost of Definition 3.9.1, `len` is the bit length, `n` is the output and `k` is the number of
factors. The hint is divide and conquer.

The concrete algorithm is the balanced binary product tree `Nat.productTree n k`: split the index
range `0, …, k - 1` at its midpoint, recursively multiply both halves, and multiply the two
half-products at the root. Its value is `Nat.productOfInts n k`, its exact step count
`Nat.productTreeSteps M n k` charges `⌈M (max (len a) (len b))⌉` at each internal node multiplying
half-products `a` and `b`, and it performs exactly `k - 1` multiplications.

The single source-facing entry `Nat.productTreeSteps_le_const_mul_size_exists` states the source's
bound in family-uniform form: for a fixed well-behaved cost `M` there is `C > 0` with
`productTreeSteps M n k ≤ C * M (len (∏ i < k, n i)) * len k` for every family `n` with
`n i > 1` and every `k ≥ 1`, so the constant is independent of the family and of `k`. Its per-family
instantiation is `Nat.productTreeSteps_le_mul_size_of_family`. The output
length is `len n` and `len k` is the bit length of the number of factors. The correctness of the
algorithm relative to `Nat.productOfInts` is the companion `Nat.productTreeValue_eq` of the
foundation. The tree data, its value bridge, the exact recurrence, the multiplication count and the
cost bound are the reusable foundation of the sibling module `Ch3.Exercise_3_9_7_ProductTree`, which
this file imports directly.
-/

public section

/-- Exercise 3.9.7 (source printing Exercise 3.46): divide and conquer. For a well-behaved
multiplication cost `M` in the sense of Definition 3.9.1 there is a constant `C > 0` such that, for
every finite family `n : ℕ → ℕ` with `k ≥ 1` and every one of the first `k` factors satisfying
`n i > 1` (the family of Exercise 3.9.17, source Exercise 3.26), the balanced divide-and-conquer
product algorithm `Nat.productTree` computes `n := ∏ i < k, n i` (by `Nat.productTreeValue_eq`) in
time `O (M (len n) * len k)`: the exact step count satisfies
`Nat.productTreeSteps M n k ≤ C * M (len (∏ i < k, n i)) * len k`, where `len = Nat.size`, so the
right-hand side is `M` at the bit length of the output `n` times the bit length of the number `k`
of factors. The constant `C` is chosen once and for all for the fixed cost model `M`, uniformly in
the family `n` and in `k`. -/
theorem Nat.productTreeSteps_le_const_mul_size_exists (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ → ℕ) (k : ℕ), 1 ≤ k → (∀ i, i < k → 1 < n i) →
      (Nat.productTreeSteps M n k : ℝ) ≤
            C * M (Nat.size (Nat.productOfInts n k)) * (Nat.size k : ℝ) :=
  sorry

/-- Exercise 3.9.7 (source printing Exercise 3.46), per-family reading: for a fixed well-behaved
multiplication cost `M`, a fixed family `n : ℕ → ℕ`, an index count `k ≥ 1` and every one of the
first `k` factors satisfying `n i > 1`, the balanced divide-and-conquer algorithm `Nat.productTree`
computes `n := ∏ i < k, n i` in time `O (M (len n) * len k)`: there is `C > 0` with
`Nat.productTreeSteps M n k ≤ C * M (len (∏ i < k, n i)) * len k`. This is an instantiation of
the family-uniform `Nat.productTreeSteps_le_const_mul_size_exists`, whose constant is already
independent of `n` and `k`. -/
theorem Nat.productTreeSteps_le_mul_size_of_family (M : ℕ → ℝ)
    (hM : WellBehavedComplexity.WellBehaved M) (n : ℕ → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hn : ∀ i, i < k → 1 < n i) :
    ∃ C : ℝ, 0 < C ∧
      (Nat.productTreeSteps M n k : ℝ) ≤
        C * M (Nat.size (Nat.productOfInts n k)) * (Nat.size k : ℝ) :=
  sorry


open ANTLocal.IntRAM in
/-- A uniform RAM program for the divide-and-conquer product. -/
theorem Nat.product_tree_actual_time (M : ℕ → ℝ) (hM : WellBehaved M)
    (hMul : MultiplicationTimeBound M) :
    ∃ program : Program, ∃ K : ℝ, ∃ C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ factors : List ℕ, factors ≠ [] → (∀ n ∈ factors, 1 < n) →
        ComputesWithin program (factors.map Int.ofNat) [(factors.prod : ℤ)]
          (K * M (bitLength factors.prod) * (bitLength factors.length : ℝ)) C d := by
  sorry

end
