/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Definition 1.1.1

Consider the integers `ℤ = {…, -2, -1, 0, 1, 2, …}`. For `a b : ℤ`, we say that `a` divides `b`
if `a * z = b` for some `z : ℤ`. If `a` divides `b` we write `a ∣ b`, and we may say that `a` is a
divisor of `b`, that `b` is a multiple of `a`, or that `b` is divisible by `a`. If `a` does not
divide `b` we write `a ∤ b`.

This is exactly the canonical divisibility relation `Dvd.dvd` on the integers: for any `Semigroup α`
the defining law is `a ∣ b ↔ ∃ c, b = a * c` (`dvd_def`), and `ℤ` carries its canonical
`Semigroup` and `CommMonoid` instances. The source wording is therefore recorded through the
existing API: there is no separate owner, and the negation symbol `∤` is rendered as `¬ a ∣ b`
since mathlib does not fix it as global notation.
-/

/- Definition 1.1.1 (canonical reuse): the divisibility relation on `ℤ` with its defining law,
together with the two orientations of the witness existential and the constructor/destructor
forms of that existential. -/
#check (Dvd.dvd : ℤ → ℤ → Prop)
#check dvd_def
#check dvd_iff_exists_eq_mul_right
#check dvd_iff_exists_eq_mul_left
#check Dvd.intro
#check Dvd.intro_left
#check Dvd.elim
#check Dvd.elim_left
#check exists_eq_mul_right_of_dvd
#check exists_eq_mul_left_of_dvd

-- The relation is genuinely the integer one: `a ∣ b` unfolds to `∃ z : ℤ, b = a * z`, and the
-- source's left-oriented writing `a * z = b` is the same existential by commutativity. The
-- source's `a ∤ b` is `¬ a ∣ b`.
example (a b : ℤ) : a ∣ b ↔ ∃ z : ℤ, b = a * z := dvd_def
example (a b : ℤ) : a ∣ b ↔ ∃ z : ℤ, a * z = b :=
  dvd_def.trans (exists_congr fun _ ↦ eq_comm)
example (a b : ℤ) : ¬ a ∣ b ↔ ¬ ∃ z : ℤ, b = a * z := not_congr dvd_def
