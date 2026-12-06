/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.Arithmetic

/-!
# Theorem 2.2.2: congruences are compatible with addition and multiplication

For `a, a', b, b', n : ℤ` with `n > 0`, if `a ≡ a' (mod n)` and `b ≡ b' (mod n)`, then
`a + b ≡ a' + b' (mod n)` and `a * b ≡ a' * b' (mod n)`.

The congruence relation is mathlib's canonical `Int.ModEq`, written `a ≡ b [ZMOD n]`. The two
independent conclusions are stated atomically in
`ReasLib/NumberTheory/Congruence/Arithmetic.lean`.
-/

public section

/- Theorem 2.2.2: for `a, a', b, b', n : ℤ` with `n > 0`, if `a ≡ a' [ZMOD n]` and
`b ≡ b' [ZMOD n]`, then `a + b ≡ a' + b' [ZMOD n]`. -/
#check (Int.ModEq.add_of_pos :
  ∀ (a a' b b' n : ℤ), 0 < n → a ≡ a' [ZMOD n] → b ≡ b' [ZMOD n] →
    a + b ≡ a' + b' [ZMOD n])

/- Theorem 2.2.2 (2): for `a, a', b, b', n : ℤ` with `n > 0`, if `a ≡ a' [ZMOD n]` and
`b ≡ b' [ZMOD n]`, then `a * b ≡ a' * b' [ZMOD n]`. -/
#check (Int.ModEq.mul_of_pos :
  ∀ (a a' b b' n : ℤ), 0 < n → a ≡ a' [ZMOD n] → b ≡ b' [ZMOD n] →
    a * b ≡ a' * b' [ZMOD n])

end
