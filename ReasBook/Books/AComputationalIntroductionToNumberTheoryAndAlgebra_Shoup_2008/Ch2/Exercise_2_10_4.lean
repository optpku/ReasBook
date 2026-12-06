/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.WilsonCriterion

/-!
# Exercise 2.10.4: a primality criterion via the factorial congruence

Source (Shoup, Exercise 2.36, attached to §2.8.4 "Square roots of `-1`
modulo `p`"): let `n ∈ ℤ` with `n > 1`. Then `n` is prime if and only if
`(n - 1)! ≡ -1 (mod n)`. The source records Wilson's theorem
(Theorem 2.22, `p` odd prime `⟹ (p - 1)! ≡ -1 (mod p)`) as the preceding background.

Translation: "`n` is prime" is `Nat.Prime n`; the source's `n > 1` is the
hypothesis `1 < n`; and the congruence `(n - 1)! ≡ -1 (mod n)` is the
residue-ring equality `((n - 1).factorial : ZMod n) = -1`.

The reusable statements live in `ReasLib.NumberTheory.WilsonCriterion`; the
checks below record the source biconditional, its two named directions, and the
canonical mathlib owner of the criterion.
-/

/-
Exercise 2.10.4: for `n > 1`, `n` is prime if and only if `(n - 1)! ≡ -1 (mod n)`,
i.e. `((n - 1).factorial : ZMod n) = -1`.
-/
#check (Nat.prime_iff_factorial_equiv_neg_one :
  ∀ {n : ℕ}, 1 < n → (Nat.Prime n ↔ ((n - 1).factorial : ZMod n) = -1))

/-
Exercise 2.10.4: if `n > 1` and `(n - 1)! ≡ -1 (mod n)`, then `n` is prime.
-/
#check (Nat.prime_of_factorial_equiv_neg_one :
  ∀ {n : ℕ}, 1 < n → ((n - 1).factorial : ZMod n) = -1 → Nat.Prime n)

/-
Exercise 2.10.4: if `n > 1` is prime, then `(n - 1)! ≡ -1 (mod n)`.
-/
#check (Nat.factorial_equiv_neg_one_of_prime :
  ∀ {n : ℕ}, 1 < n → Nat.Prime n → ((n - 1).factorial : ZMod n) = -1)

/-
The canonical mathlib form of the factorial primality criterion.
-/
#check (Nat.prime_iff_fac_equiv_neg_one :
  ∀ {n : ℕ}, n ≠ 1 → (Nat.Prime n ↔ ((n - 1).factorial : ZMod n) = -1))
