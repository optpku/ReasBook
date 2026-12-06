/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Arithmetic compatibility of integer congruences

Congruence modulo `n` is compatible with addition and multiplication: congruent pairs of
integers may be added or multiplied componentwise, and the resulting sums and products remain
congruent modulo `n`. These results keep the positivity of the modulus explicit.
-/

public section

namespace Int.ModEq

/-- For integers `a`, `a'`, `b`, `b'` and a positive modulus `n`, if `a ≡ a' [ZMOD n]` and
`b ≡ b' [ZMOD n]`, then `a + b ≡ a' + b' [ZMOD n]`. -/
theorem add_of_pos (a a' b b' n : ℤ) (hn : 0 < n)
    (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    a + b ≡ a' + b' [ZMOD n] := by
      exact ha.add hb

/-- For integers `a`, `a'`, `b`, `b'` and a positive modulus `n`, if `a ≡ a' [ZMOD n]` and
`b ≡ b' [ZMOD n]`, then `a * b ≡ a' * b' [ZMOD n]`. -/
theorem mul_of_pos (a a' b b' n : ℤ) (hn : 0 < n)
    (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n]) :
    a * b ≡ a' * b' [ZMOD n] := by
      exact ha.mul hb

end Int.ModEq

end
