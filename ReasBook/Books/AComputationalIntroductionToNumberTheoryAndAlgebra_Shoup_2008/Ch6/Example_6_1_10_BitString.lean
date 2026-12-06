/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The additive group of `n`-bit strings under exclusive or

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 146.



Translation: an `n`-bit string is a function `Fin n → ZMod 2`, packaged as the transparent
abbreviation `Ch6.BitString n`. A bit is a residue modulo `2`, and exclusive or of two strings is
the pointwise sum of their bits; in `ZMod 2` one has `x + x = 0`, so every bit is its own additive
inverse. Mathlib's canonical `Pi.addCommGroup` then endows every `Ch6.BitString n` with an
abelian-group structure whose addition is coordinatewise exclusive or, whose identity is the
all-zero string and whose inverse is the identity.

This module is a reusable foundation: later Chapter 6 and coding-theory items that use `n`-bit
strings and their exclusive-or group import it directly rather than the full item file.
-/

public section

namespace Ch6

/-- The source's set of `n`-bit strings, modeled as the transparent abbreviation
`Ch6.BitString n := Fin n → ZMod 2`, so that bit positions are indexed by `Fin n` and the
pointwise abelian-group structure of mathlib's `Pi.addCommGroup` on `ZMod 2` applies without a new
carrier. -/
abbrev BitString (n : ℕ) : Type := Fin n → ZMod 2

/-- The canonical abelian-group structure on the source's `n`-bit strings: mathlib's pointwise
`Pi.addCommGroup` over `ZMod 2`, so that the operation on `Ch6.BitString n` is coordinatewise
exclusive or, the identity is the all-zero string, and every string is its own inverse. -/
instance bitStringAddCommGroup (n : ℕ) : AddCommGroup (BitString n) :=
  Pi.addCommGroup

/-- The pointwise operation: adding two `n`-bit strings adds their bits position by position,
`(a + b) i = a i + b i`, which is the source's exclusive or. -/
theorem bitString_add_apply (n : ℕ) (a b : BitString n) (i : Fin n) :
    (a + b) i = a i + b i :=
  Pi.add_apply a b i

/-- The identity of the exclusive-or group is the all-zero bit string: every bit of
`(0 : BitString n)` is zero. -/
theorem bitString_zero_apply (n : ℕ) (i : Fin n) :
    (0 : BitString n) i = 0 :=
  rfl

/-- Negation of a bit string is the bitwise negation, `(-a) i = -(a i)`. -/
theorem bitString_neg_apply (n : ℕ) (a : BitString n) (i : Fin n) :
    (-a) i = -(a i) :=
  Pi.neg_apply a i

/-- Every bit string is its own additive inverse with respect to exclusive or: since each bit
satisfies `-x = x` in `ZMod 2`, negation acts as the identity on `BitString n`. -/
theorem bitString_neg (n : ℕ) (a : BitString n) :
    -a = a :=
  sorry

/-- Coordinatewise form of the self-inverse law: negating a bit string leaves every bit unchanged,
`(-a) i = a i`. -/
theorem bitString_self_neg (n : ℕ) (a : BitString n) (i : Fin n) :
    (-a) i = a i :=
  sorry

end Ch6

end
