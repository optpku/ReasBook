/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic

/-!
# Remark 2.5.3: congruences modulo `n` versus the residue ring `Z_n`

In general, one has a choice between working with congruences modulo `n`, or with the algebraic
structure `Z_n`; ultimately, the choice is one of taste and convenience, and it depends on what one
prefers to treat as "first class objects": integers and congruence relations, or elements of `Z_n`.

The remark asserts no theorem. Both viewpoints already have exact canonical owners in mathlib: the
congruence relation on integers is `Int.ModEq` (notation `a ≡ b [ZMOD n]`), and the residue ring
`Z_n` is `ZMod n`. Choosing integers as first class objects means working with `ℤ` together with
`Int.ModEq`; choosing elements of `Z_n` means working in the carrier `ZMod n`. The canonical
dictionary between the two treatments is `ZMod.intCast_eq_intCast_iff`, which says that two integer
representatives give the same element of `ZMod n` precisely when they are congruent modulo `n`; the
natural-number variant is `ZMod.natCast_eq_natCast_iff`. This file therefore introduces no new
declarations, aliases, or instances and records the remark by the labeled checks below.
-/

/- Remark 2.5.3: one may work with congruences modulo `n` (integers and `Int.ModEq` as first class
objects) or with the algebraic structure `Z_n`, i.e. the carrier `ZMod n`; the choice is one of
taste and convenience. The canonical owners and the dictionary between the two viewpoints:
-/
#check (ZMod.intCast_eq_intCast_iff :
  ∀ (a b : ℤ) (n : ℕ), (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [ZMOD n])
#check (Int.ModEq : ℤ → ℤ → ℤ → Prop)
#check (ZMod : ℕ → Type)
#check (ZMod.natCast_eq_natCast_iff :
  ∀ (a b n : ℕ), (a : ZMod n) = (b : ZMod n) ↔ a ≡ b [MOD n])
