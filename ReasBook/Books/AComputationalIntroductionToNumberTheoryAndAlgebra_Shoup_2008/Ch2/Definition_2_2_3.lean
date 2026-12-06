/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_2_2

public section

/-!
# Definition 2.2.3: the modulus of a congruence

Definition 2.2.3: the number `n` appearing in a congruence `a ≡ b (mod n)` is called the
*modulus* of the congruence.

Mathlib owns the congruence as the canonical proposition `Int.ModEq n a b`, written
`a ≡ b [ZMOD n]`, and the `n` slot is precisely the source's modulus: it is the divisor in
`n ∣ b - a` (`Int.modEq_iff_dvd`) and it is the integer whose additive shifts do not change
the congruence (`Int.modEq_modulus_add_iff`). The source's warning that the `mod` of a
congruence is *not* the integer remainder operation is recorded by the `Int.emod` check below;
the residue-class face of a fixed modulus is `ZMod.intCast_eq_intCast_iff`.

No new owner is introduced: an identity accessor extracting `n` from `Int.ModEq n a b` would
carry no mathematical content. The labeled entry is therefore a direct canonical reuse, and
the fixed-modulus residue-class dictionary is cited from mathlib as
`ZMod.intCast_eq_intCast_iff`.
-/

/- Definition 2.2.3: the number `n` appearing in `a ≡ b (mod n)` is called the modulus of the
congruence. The canonical owner is `Int.ModEq n a b`, whose first argument `n` is that modulus,
as witnessed by the divisor reading `Int.modEq_iff_dvd` and the modulus-shift invariance
`Int.modEq_modulus_add_iff`. The residue-class reading with fixed modulus `n` is
`ZMod.intCast_eq_intCast_iff`, and `Int.emod` (notation `%`) is the integer remainder, a
different operation from the `mod` of a congruence. -/
#check (Int.ModEq : ℤ → ℤ → ℤ → Prop)

#check Int.modEq_iff_dvd
#check Int.modEq_modulus_add_iff
#check ZMod.intCast_eq_intCast_iff
#check Int.emod

/-- A congruence with the standard modulus: `10` and `3` have the same residue modulo `7`,
in the modulus-explicit divisor form of `Int.modEq_iff_dvd`. -/
example : (10 : ℤ) ≡ 3 [ZMOD 7] ↔
    (7 : ℤ) ∣ 3 - 10 :=
  Int.modEq_iff_dvd
