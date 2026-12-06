/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.Group.Int.Units

/-!
# Definition 1.2.5: relatively prime integers

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 25.





See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 25.





* `Int.isCoprime_iff_gcd_eq_one'` ties the owner to the source's `gcd(a, b) = 1` clause;
* `Int.isCoprime_iff_forall_dvd_isUnit` and its `±1` restatement
  `Int.isCoprime_iff_dvd_eq_one_or_neg_one` render the source's "the only common divisors are `±1`";
* `Int.isCoprime_iff_exists_bezout` is the unfolding specification of the owner, exposing the
  Bézout form used elsewhere in the chapter.

The canonical mathlib API underlying this definition is collected in the `#check` block at the end.
-/

public section

namespace Int

/-- Definition 1.2.5 (1): two integers `a` and `b` are relatively prime, `IsCoprime a b`, exactly
when `gcd(a, b) = 1`. This is the source's first characterization, with `Int.gcd` the greatest
common divisor; it re-orients mathlib's `Int.isCoprime_iff_gcd_eq_one` for use as a rewrite bridge
from the canonical owner to the gcd condition. -/
theorem isCoprime_iff_gcd_eq_one' (a b : ℤ) : IsCoprime a b ↔ Int.gcd a b = 1 :=
  sorry

/-- Definition 1.2.5 (2): two integers `a` and `b` are relatively prime exactly when every common
divisor of `a` and `b` is a unit. Over `ℤ` the units are `±1`, so this is the source's "the only
common divisors of `a` and `b` are `±1`" in unit form. -/
theorem isCoprime_iff_forall_dvd_isUnit (a b : ℤ) :
    IsCoprime a b ↔ ∀ d : ℤ, d ∣ a → d ∣ b → IsUnit d :=
  sorry

/-- Definition 1.2.5 (3): literal `±1` form of the "only common divisors" characterization: `a`
and `b` are relatively prime exactly when every common divisor `d` of `a` and `b` satisfies
`d = 1 ∨ d = -1`. This is `Int.isCoprime_iff_forall_dvd_isUnit` rewritten through
`Int.isUnit_iff`. -/
theorem isCoprime_iff_dvd_eq_one_or_neg_one (a b : ℤ) :
    IsCoprime a b ↔ ∀ d : ℤ, d ∣ a → d ∣ b → d = 1 ∨ d = -1 :=
  sorry

/-- Unfolding specification of the canonical owner over `ℤ`: `a` and `b` are relatively prime
exactly when Bézout coefficients exist, `∃ s t : ℤ, s * a + t * b = 1`. This exposes the
constructive form of `IsCoprime` used as a hypothesis and construction surface downstream. -/
theorem isCoprime_iff_exists_bezout (a b : ℤ) :
    IsCoprime a b ↔ ∃ s t : ℤ, s * a + t * b = 1 :=
  sorry

end Int

-- Canonical mathlib API underlying Definition 1.2.5: the owner `IsCoprime`, its gcd, ℕ and Bézout
-- forms, the unit-divisor elimination rule, the greatest common divisor itself, and the ℤ unit
-- characterization behind the `±1` wording.
#check IsCoprime
#check Int.isCoprime_iff_gcd_eq_one
#check Int.isCoprime_iff_nat_coprime
#check IsCoprime.isUnit_of_dvd'
#check Int.gcd
#check Int.isUnit_iff

-- The source's two clauses, restated directly at the canonical owner over `ℤ`.
example (a b : ℤ) : IsCoprime a b ↔ Int.gcd a b = 1 := Int.isCoprime_iff_gcd_eq_one
example (a b : ℤ) : IsCoprime a b ↔ ∀ d : ℤ, d ∣ a → d ∣ b → d = 1 ∨ d = -1 :=
  Int.isCoprime_iff_dvd_eq_one_or_neg_one a b

end
