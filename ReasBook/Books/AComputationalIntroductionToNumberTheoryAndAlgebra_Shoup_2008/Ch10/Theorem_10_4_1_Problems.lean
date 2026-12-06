/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_1_SearchProblem

/-!
# The factoring and totient problems of §10.4

Source (Shoup, §10.4, opening): "the problem of factoring `n`" and "the problem of computing
`φ(n)`". Their observable answers are exactly the complete factorization `n.factorization` — the
exponent vector of (10.13) `n = p₁ ^ e₁ * ⋯ * pᵣ ^ eᵣ` — and the value `n.totient = φ(n)`. The two
answers live in different types (`ℕ →₀ ℕ` and `ℕ`), so the problems are separate `SearchProblem`
owners with no shared, partially unconstrained answer carrier.

Instances are the `n ≥ 1` on both sides (both the factorization and `φ` are meaningful at
`n = 1`), and the input length is the bit length `Nat.size n`. `factorizationProblem_spec` and
`totientProblem_spec` expose the three fields exactly; the displayed product of (10.13) is
`Ch10.totient_eq_prod_factorization_of_factorization` in `Ch10/Theorem_10_4_1.lean`.

-/

@[expose] public section

namespace Ch10

/-- The source's *factoring problem*: given `n ≥ 1`, produce the complete factorization
(10.13) `n.factorization`. The answer type is the prime-exponent vector `ℕ →₀ ℕ` itself, the
instances are the `1 ≤ n`, and the input length is the bit length `Nat.size n`. -/
def factorizationProblem : SearchProblem ℕ (ℕ →₀ ℕ) where
  isInstance := fun n ↦ 1 ≤ n
  sol := fun n m ↦ m = n.factorization
  len := Nat.size

/-- Companion spec for `Ch10.factorizationProblem`: its instances are exactly the `n ≥ 1`, its
answers `m` are exactly the complete factorizations `m = n.factorization`, and its input length is
`Nat.size n`. -/
theorem factorizationProblem_spec (n : ℕ) (m : ℕ →₀ ℕ) :
    factorizationProblem.isInstance n ↔ 1 ≤ n ∧
      (factorizationProblem.sol n m ↔ m = n.factorization) ∧
      factorizationProblem.len n = Nat.size n := by
  simp [factorizationProblem]

/-- The source's *totient problem*: given `n ≥ 1`, compute `φ(n)`. The answer type is `ℕ` — the
observable value of `Nat.totient` — the instances are the `1 ≤ n`, and the input length is the bit
length `Nat.size n`. -/
def totientProblem : SearchProblem ℕ ℕ where
  isInstance := fun n ↦ 1 ≤ n
  sol := fun n v ↦ v = n.totient
  len := Nat.size

/-- Companion spec for `Ch10.totientProblem`: its instances are exactly the `n ≥ 1`, its answers
`v` are exactly the totient values `v = φ(n)`, and its input length is `Nat.size n`. -/
theorem totientProblem_spec (n v : ℕ) :
    totientProblem.isInstance n ↔ 1 ≤ n ∧
      (totientProblem.sol n v ↔ v = n.totient) ∧
      totientProblem.len n = Nat.size n := by
  simp [totientProblem]

/-- For a valid positive input, a genuine answer `m`
of `Ch10.factorizationProblem` on `n` evaluates, through the product (10.13), to a genuine answer of
`Ch10.totientProblem` on `n`. -/
theorem totientProblem_sol_of_factorization_sol {n : ℕ} {m : ℕ →₀ ℕ}
    (hn : factorizationProblem.isInstance n) (hm : factorizationProblem.sol n m) :
    totientProblem.sol n (∏ p ∈ m.support, p ^ (m p - 1) * (p - 1)) := by
  change 1 ≤ n at hn
  change m = n.factorization at hm
  subst m
  exact (Nat.totient_eq_prod_factorization (Nat.ne_of_gt hn)).symm

end Ch10
