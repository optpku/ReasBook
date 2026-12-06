/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Composite

/-!
# Proposition 1.1.1: compositeness as a nontrivial factorization

The source defines: a positive integer `n` is prime if `n > 1` and no positive integers other than
`1` and `n` divide `n`; it is composite if `n > 1` but not prime; and `1` is neither. It then
records the criterion of this item, "Evidently, `n` is composite if and only if `n = a * b` for
some integers `a, b` with `1 < a < n` and `1 < b < n`", followed by the first few primes
`2, 3, 5, 7, 11, 13, 17, …`.

The reusable API lives in `ReasLib/NumberTheory/Composite.lean`: the predicate `Nat.Composite`
together with its unfolding lemma, the integer and natural-number factorization criteria, the fact
that `1` is not composite, and the classification of the primes at most `17`. This file retains
the label-associated source bridges.
-/

public section

/- Proposition 1.1.1 (1): `n` is composite if and only if `n = a * b` for integers `a, b` with
`1 < a < n` and `1 < b < n`. -/
#check (Nat.composite_iff_exists_int_mul :
  ∀ n : ℕ, n.Composite ↔ ∃ a b : ℤ, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ (n : ℤ) = a * b)

/- Proposition 1.1.1 (2): the first few primes are `2, 3, 5, 7, 11, 13, 17, …`, recorded here as
the primes at most `17`. -/
#check (Nat.primes_list_eq_first_primes :
  (Finset.filter Nat.Prime (Finset.Icc 2 17) : Finset ℕ) = {2, 3, 5, 7, 11, 13, 17})

/-! Companion bridges to the remaining declarations of the owner module. -/

#check (Nat.Composite : ℕ → Prop)
#check (Nat.composite_iff : ∀ n : ℕ, n.Composite ↔ 2 ≤ n ∧ ¬ n.Prime)
#check (Nat.composite_iff_exists_mul :
  ∀ n : ℕ, n.Composite ↔ ∃ a b : ℕ, 1 < a ∧ a < n ∧ 1 < b ∧ b < n ∧ a * b = n)
#check (Nat.not_composite_one : ¬ Nat.Composite 1)

end
