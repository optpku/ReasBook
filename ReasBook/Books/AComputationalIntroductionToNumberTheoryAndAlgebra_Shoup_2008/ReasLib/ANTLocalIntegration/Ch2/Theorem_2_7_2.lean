/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 2.7.2: Euler's theorem

Source (§2.7, Theorem 2.13 in Shoup). Let `n` be a positive integer and let
`α ∈ Z*_n`. Then `α ^ φ(n) = 1`. In particular, the multiplicative order of `α` divides `φ(n)`.

Translation: the unit group `Z*_n` is `(ZMod n)ˣ`, the Euler exponent `φ(n)` is `Nat.totient n`,
and `α = 1` is equality in the unit group. The first clause is mathlib's `ZMod.pow_totient`; the
second follows from `orderOf_dvd_iff_pow_eq_one`. The coprime-integer congruence form
`a ^ φ(n) ≡ 1 [MOD n]` is `Nat.ModEq.pow_totient`.

Statements only; every proof body is `:= sorry`.
-/

namespace ZMod.Units

public section

/-- Theorem 2.7.2 (1) (Shoup, Theorem 2.13, Euler's theorem): let `n` be a positive integer and
let `α ∈ Z*_n`. Then `α ^ φ(n) = 1` in `Z*_n`, i.e. `α ^ Nat.totient n = 1`. -/
theorem pow_totient_eq_one {n : ℕ} (α : (ZMod n)ˣ) (hn : 0 < n) :
    α ^ Nat.totient n = 1 :=
  ZMod.pow_totient α

/-- Theorem 2.7.2 (2) (Shoup, Theorem 2.13, second clause): let `n` be a positive integer and
let `α ∈ Z*_n`. Then the multiplicative order of `α` divides `φ(n)`, i.e.
`orderOf α ∣ Nat.totient n`. -/
theorem orderOf_dvd_totient {n : ℕ} (α : (ZMod n)ˣ) (hn : 0 < n) :
    orderOf α ∣ Nat.totient n :=
  orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_totient α)

/-- Theorem 2.7.2 (residue bridge): the integer congruence form of Euler's theorem. If `a` and
`n` are coprime natural numbers, then `a ^ φ(n) ≡ 1 (mod n)`. -/
theorem natCast_pow_totient_eq_one {n a : ℕ} (hcop : Nat.Coprime a n) :
    (a : ZMod n) ^ Nat.totient n = 1 :=
  by
    have h := ZMod.pow_totient (ZMod.unitOfCoprime a hcop)
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] using
      congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) h

end

end ZMod.Units

-- Theorem 2.7.2: canonical mathlib anchors for the items above.
#check @ZMod.pow_totient
#check @Nat.ModEq.pow_totient
#check @orderOf_dvd_iff_pow_eq_one
#check @ZMod.card_units_eq_totient
#check ZMod.Units.pow_totient_eq_one
#check ZMod.Units.orderOf_dvd_totient
#check ZMod.Units.natCast_pow_totient_eq_one
