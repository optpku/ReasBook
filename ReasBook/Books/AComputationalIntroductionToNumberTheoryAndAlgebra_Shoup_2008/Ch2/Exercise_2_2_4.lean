/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.ModEqBasic

public section

/-!
# Exercise 2.2.4: combining congruences with coprime moduli

Let `a b n n' : ℤ` with `n > 0`, `n' > 0`, and `gcd n n' = 1`. If `a ≡ b (mod n)` and
`a ≡ b (mod n')`, then `a ≡ b (mod n * n')`.

The reusable core is `Int.ModEq.mul_of_coprime`, which states the implication for arbitrary
integral moduli whose absolute values are coprime; the textbook positivity hypotheses are a
special case. The source entry below records that reuse.
-/

/-
Exercise 2.2.4: for `a b n n' : ℤ` with coprime `natAbs` moduli, congruence modulo both `n` and
`n'` implies congruence modulo the product `n * n'`.
-/
#check (Int.ModEq.mul_of_coprime : ∀ (a b n n' : ℤ), Nat.Coprime n.natAbs n'.natAbs →
  a ≡ b [ZMOD n] → a ≡ b [ZMOD n'] → a ≡ b [ZMOD n * n'])
