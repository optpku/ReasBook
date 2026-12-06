/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Order.Interval.Finset.Nat
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Proposition_1_1_1

public section

/-!
# Exercise 1.3.10: arbitrarily long runs of composite integers

The source (printed as Exercise 1.28, repo label `Exercise 1.3.10`) asks: "Show that for every
positive integer `k`, there exist `k` consecutive composite integers. Thus, there are arbitrarily
large gaps between primes."

The construction is the classical factorial block: `((k + 1)! + 2), ((k + 1)! + 3), …,
((k + 1)! + (k + 1))` are `k` consecutive composite integers, because `d ∣ (k+1)!` and `2 ≤ d`
make `d` a proper divisor of `(k+1)! + d` for each `2 ≤ d ≤ k + 1`. Compositeness is the project
notion `Nat.Composite` from `Ch1/Proposition_1_1_1.lean`; the block itself is recorded as the
concrete `Finset` data owner `Nat.consecutiveComposite`.
-/

namespace Nat

/-- The concrete block of `k` consecutive integers produced by the source's factorial
construction, namely the elements `(k + 1)! + d` for `d ∈ {2, 3, …, k + 1}`. This is the reusable
data owner for the source's "`k` consecutive composite integers". -/
def consecutiveComposite (k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (k + 1)).image (fun d ↦ (k + 1)! + d)

/-- Membership specification for `Nat.consecutiveComposite`: an integer lies in the block exactly
when it is `(k + 1)! + m` for some index `m ∈ {2, …, k + 1}`. -/
theorem mem_consecutiveComposite {k d : ℕ} :
    d ∈ consecutiveComposite k ↔ ∃ m ∈ Finset.Icc 2 (k + 1), d = (k + 1)! + m :=
  sorry

/-- Forward membership in the block: for every index `d ∈ {2, …, k + 1}`, the explicit witness
`(k + 1)! + d` belongs to `Nat.consecutiveComposite k`. -/
theorem factorial_add_mem_consecutiveComposite {k d : ℕ} (hd : d ∈ Finset.Icc 2 (k + 1)) :
    (k + 1)! + d ∈ consecutiveComposite k :=
  sorry

/-- The block `Nat.consecutiveComposite k` really has `k` distinct members, so the source's
"`k` consecutive composite integers" are not a shorter run in disguise. -/
theorem consecutiveComposite_card (k : ℕ) : (consecutiveComposite k).card = k :=
  sorry

/-- Exercise 1.3.10 (1): for every positive integer `k`, there exist `k` consecutive composite
integers, namely the run `(k + 1)! + 2, …, (k + 1)! + (k + 1)`. -/
theorem exists_consecutive_composite {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, ∀ d ∈ Finset.Icc 1 k, (n + d).Composite :=
  sorry

/-- Exercise 1.3.10 (2): "there are arbitrarily large gaps between primes". Concretely, for every
`k` there are primes `p < q` whose gap `q - p` is at least `k`. This is the second independent
clause of the source, stated separately from `Nat.exists_consecutive_composite`. -/
theorem exists_primeGap (k : ℕ) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ k ≤ q - p :=
  sorry

/-- Concrete-witness companion for `Nat.exists_consecutive_composite`: the explicit classical
block starting at `n = (k + 1)! + 1` supplies a named witness, since `n + 1, …, n + k` is the run
`(k + 1)! + 2, …, (k + 1)! + (k + 1)` of `k` consecutive composite integers, matching
`Nat.consecutiveComposite k`. -/
theorem consecutive_composite_witness {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, n = (k + 1)! + 1 ∧ ∀ d ∈ Finset.Icc 1 k, (n + d).Composite :=
  sorry

/-- Consecutive primes can enclose arbitrarily many composite integers. -/
theorem exists_consecutive_prime_gap (k : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ k < q-p ∧
      ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by sorry

end Nat

-- Canonical mathlib facts underlying the factorial construction and its prime-gap corollary.
#check @Nat.Composite
#check @Nat.composite_iff
#check @Nat.dvd_factorial
#check @Nat.factorial_pos
#check @Nat.not_prime_mul
#check @Nat.exists_infinite_primes

end
