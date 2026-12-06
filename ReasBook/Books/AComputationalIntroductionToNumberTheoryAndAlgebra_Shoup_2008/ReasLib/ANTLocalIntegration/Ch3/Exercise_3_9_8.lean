/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_7_ProductTree

/-!
# Exercise 3.9.8: the power-law cost on a common-length family

The source (printed as "Exercise 3.47") follows up Exercise 3.46, whose algorithm, cost model and
family hypotheses are those of Exercise 3.9.7: the balanced tree `productTree` (owner
`Nat.productTree`) computes `productOfInts n k = ∏ i < k, n i` in exactly
`Nat.productTreeSteps M n k` steps, and `Nat.exists_le_mul_size` gives the bound
`productTreeSteps M n k ≤ C * M (len (∏ i < k, n i)) * len k`.

Here every input `n i` has the same length `ℓ` and the multiplication cost is the power law
`M ℓ = α * ℓ ^ β` with `α > 0` and `β > 1`. Because `len k` is absorbed into the growing
`M (len (∏ i < k, n i))` along `atTop`, the factor `len k` of the previous exercise disappears and
the running time is `O (M (len n))` as the number of factors grows, for each fixed family `n`.

`Nat.productTreeSteps_powerLaw_sameLength_isBigO` is the literal mathlib relation
`=O[atTop]`; `Nat.productTreeSteps_powerLaw_sameLength_isBigO_spec` is the same bound in the
numeric-tail reading of Definition 3.2.2, with constants that may depend on the family `n` but not
on `k`. Since that tail form is the Definition 3.2.2 translation of the single source
assertion, it is an unlabeled companion of the labeled statement rather than an independent
clause.
-/

public section

open Filter Asymptotics

namespace Nat

/-- Exercise 3.9.8: the source Exercise 3.47 `O` form. For the power-law multiplication cost
`M ℓ = α * ℓ ^ β` with `α > 0` and `β > 1` and a fixed family `n` of factors `n i > 1` all
of the same length `ℓ`, the divide-and-conquer algorithm of Exercise 3.9.7 runs in time
`O (M (len n))`
with `n = ∏ i < k, n i` as the number of factors `k` grows:
`(fun k ↦ productTreeSteps M n k) =O[atTop]`
`(fun k ↦ α * (len (∏ i < k, n i)) ^ β)`. -/
theorem productTreeSteps_powerLaw_sameLength_isBigO (α β : ℝ) (hα : 0 < α) (hβ : 1 < β)
    (n : ℕ → ℕ) (ℓ : ℕ) (hn : ∀ i, 1 < n i)
    (hsize : ∀ i, Nat.size (n i) = ℓ) :
    (fun k : ℕ ↦ (productTreeSteps (fun j : ℕ ↦ α * (j : ℝ) ^ β) n k : ℝ)) =O[atTop]
      fun k : ℕ ↦ α * (Nat.size (productOfInts n k) : ℝ) ^ β :=
  sorry

/-- Companion tail form of the Exercise 3.9.8 `O` estimate, in the `|f| ≤ c * g` reading of
Definition 3.2.2. For the power-law multiplication cost `M ℓ = α * ℓ ^ β` with `α > 0` and
`β > 1` and a fixed family `n` of factors `n i > 1` all of the same length `ℓ`, there are `c > 0`
and `k₀` with `|productTreeSteps M n k| ≤ c * (α * (len (∏ i < k, n i)) ^ β)`
for every `k ≥ k₀`, where
`c` is the bound constant. -/
theorem productTreeSteps_powerLaw_sameLength_isBigO_spec (α β : ℝ) (hα : 0 < α) (hβ : 1 < β)
    (n : ℕ → ℕ) (ℓ : ℕ) (hn : ∀ i, 1 < n i)
    (hsize : ∀ i, Nat.size (n i) = ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      |(productTreeSteps (fun j : ℕ ↦ α * (j : ℝ) ^ β) n k : ℝ)| ≤
        c * (α * (Nat.size (productOfInts n k) : ℝ) ^ β) :=
  sorry


/-- The bound is uniform over all equal-length inputs and uses actual integer
instructions. The product tree's multiplication estimate above supplies the
improvement over its general logarithmic-depth bound. -/
theorem product_tree_equal_length_actual_time (α β : ℝ) (hα : 0 < α) (hβ : 1 < β)
    (hMul : ANTLocal.IntRAM.MultiplicationTimeBound (fun ℓ ↦ α * (ℓ : ℝ) ^ β)) :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K : ℝ, ∃ C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ (factors : List ℕ) (inputLength : ℕ), factors ≠ [] →
        (∀ n ∈ factors, 1 < n ∧ n.size = inputLength) →
        ANTLocal.IntRAM.ComputesWithin program (factors.map Int.ofNat) [(factors.prod : ℤ)]
          (K * (α * (ANTLocal.IntRAM.bitLength factors.prod : ℝ) ^ β)) C d := by
  sorry

end Nat

end
