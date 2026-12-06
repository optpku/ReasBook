/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Exercise 2.7.6: a power identity in `ZMod n`

Source (Shoup, Exercise 2.31). For every positive integer `n` and every `α ∈ Z_n`, one has
`α ^ n = α ^ (n - φ(n))`. All proofs are deferred.
-/

namespace ZMod

public section

/-- Exercise 2.7.6 (Shoup, Exercise 2.31): for every positive integer `n` and every residue
`α : ZMod n`, the power identity `α ^ n = α ^ (n - φ(n))` holds, where `φ(n) = n.totient`. -/
theorem totient_pow_card (n : ℕ) (hn : 0 < n) (α : ZMod n) :
    α ^ n = α ^ (n - n.totient) :=
  sorry

end

end ZMod

namespace Nat.ModEq

/-- Exercise 2.7.6, integer congruence form: for every positive integer `n` and every
integer `a`, one has `a ^ n ≡ a ^ (n - φ(n)) (mod n)`. -/
public theorem pow_card_sub_totient (n : ℕ) (hn : 0 < n) (a : ℤ) :
    a ^ n ≡ a ^ (n - n.totient) [ZMOD n] :=
  sorry

/-- Exercise 2.7.6, natural-number congruence form: for every positive integer `n` and
every natural number `a`, one has `a ^ n ≡ a ^ (n - φ(n)) (mod n)`. -/
public theorem natCast_pow_card_sub_totient (n : ℕ) (hn : 0 < n) (a : ℕ) :
    a ^ n ≡ a ^ (n - n.totient) [MOD n] :=
  sorry

end Nat.ModEq
