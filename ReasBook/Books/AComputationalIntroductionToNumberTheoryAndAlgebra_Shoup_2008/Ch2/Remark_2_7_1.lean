/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Remark 2.7.1: the ambient setup of §2.7

Source (§2.7 "Euler's theorem and Fermat's little theorem", the section opener):

> Let `n` be a positive integer, and let `α ∈ Z*_n`.

This item fixes the ambient data of the whole section — a modulus `n` and a unit `α` of the residue
ring `Z_n` — rather than asserting any mathematical claim of §2.7. Translation dictionary: the
residue ring `Z_n` is `ZMod n` and its unit group `Z*_n` is the unit group `(ZMod n)ˣ`, so the
source's `α ∈ Z*_n` is an element `α : (ZMod n)ˣ`; the coprime reading `gcd(a, n) = 1` of a unit
representative is `ZMod.isUnit_iff_coprime`. The source's "`n` is a positive integer" is an ambient
side condition of the §2.7 statements, stated explicitly as `0 < n` by the items that need it, and
not a property of the carrier: `Nonempty ((ZMod n)ˣ)` holds for every `n` (witnessed by `1`) and so
encodes no positivity.

No new owner is introduced here. The canonical mathlib owners used throughout §2.7 — the residue
ring `ZMod n`, its units `(ZMod n)ˣ`, the power-sequence owner `Submonoid.powers`, the
multiplicative-order family `orderOf`, and the Euler exponent `Nat.totient` — are recorded below as
a labeled `#check` block, together with the forward anchor `ZMod.pow_totient` for Euler's theorem.
-/

/- Remark 2.7.1 (canonical reuse): the residue ring `Z_n`, its unit group `Z*_n`, the power sequence
`Submonoid.powers`, the multiplicative order `orderOf`, and the Euler exponent `Nat.totient`. -/
#check @ZMod
#check @ZMod.isUnit_iff_coprime
#check @ZMod.unitOfCoprime
#check @Submonoid.powers
#check @Submonoid.coe_powers
#check @Submonoid.mem_powers
#check @Submonoid.mem_powers_iff
#check @orderOf
#check @orderOf_eq_iff
#check @pow_orderOf_eq_one
#check @orderOf_dvd_iff_pow_eq_one
#check @orderOf_pos_iff
#check @exists_zpow_eq_one
#check @isOfFinOrder_of_finite
#check @orderOf_eq_card_powers
#check @Nat.totient
#check @ZMod.pow_totient

/- Remark 2.7.1: every `n : ℕ` and every unit `α : (ZMod n)ˣ` of the residue ring `ZMod n`, the
source's ambient pair "a positive integer `n` together with `α ∈ Z*_n`". -/
#check ((fun (n : ℕ) (α : (ZMod n)ˣ) => α) : ∀ (n : ℕ), (ZMod n)ˣ → (ZMod n)ˣ)
