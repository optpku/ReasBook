/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

/-!
# Elementary dictionary for congruence of integers

The canonical congruence relation on `ℤ` is `Int.ModEq n a b`, written `a ≡ b [ZMOD n]`. This
module records the equivalent characterizations of that relation in the direct forms
`n ∣ a - b` and `a = b + n * y`, together with the negated forms.
-/

namespace Int.ModEq

/-- An integer `a` is congruent to `b` modulo `n` exactly when `n` divides the difference
`a - b`. -/
theorem modEq_iff_dvd_sub {a b n : ℤ} : a ≡ b [ZMOD n] ↔ n ∣ a - b :=
  sorry

/-- An integer `a` is congruent to `b` modulo `n` exactly when `a = b + n * y` for some
integer `y`. -/
theorem modEq_iff_eq_add_mul {a b n : ℤ} : a ≡ b [ZMOD n] ↔ ∃ y : ℤ, a = b + n * y :=
  sorry

/-- Non-congruence of `a` and `b` modulo `n` is non-divisibility of `b - a` by `n`;
equivalently, `n ∤ (a - b)`. -/
theorem not_modEq_iff {a b n : ℤ} : ¬ a ≡ b [ZMOD n] ↔ ¬ n ∣ b - a :=
  sorry

/-- The specialization of non-congruence to the class of `0`: `a` is not congruent to `0`
modulo `n` exactly when `n` does not divide `a`. -/
theorem not_modEq_zero_iff_not_dvd {a n : ℤ} : ¬ a ≡ 0 [ZMOD n] ↔ ¬ n ∣ a :=
  sorry

/-- If `a ≡ b [ZMOD n]` and `a ≡ b [ZMOD n']` and the absolute values of `n` and `n'` are
coprime, then `a ≡ b [ZMOD n * n']`. -/
theorem mul_of_coprime (a b n n' : ℤ) (hcop : Nat.Coprime n.natAbs n'.natAbs)
    (h : a ≡ b [ZMOD n]) (h' : a ≡ b [ZMOD n']) : a ≡ b [ZMOD n * n'] :=
  sorry

end Int.ModEq
