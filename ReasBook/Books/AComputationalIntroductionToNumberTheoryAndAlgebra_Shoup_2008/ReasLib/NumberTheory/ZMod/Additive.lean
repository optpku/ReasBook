/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Additive identity and inverse laws for integer residue classes

For every modulus `n`, the residue classes `ZMod n` form an abelian group under addition, with
`(0 : ZMod n)` the additive identity and `-((a : ZMod n))` the additive inverse of the integer
cast `(a : ZMod n)`. These statements record the corresponding concrete arithmetic identities.
-/

public section

namespace ZMod

/-- The residue class `(0 : ZMod n)` is the additive identity on the left: for every integer `a`,
`0 + (a : ZMod n) = (a : ZMod n)`. -/
theorem intCast_zero_add (n : ℕ) (a : ℤ) :
    (0 : ZMod n) + (a : ZMod n) = (a : ZMod n) := sorry

/-- The residue class `(0 : ZMod n)` is the additive identity on the right: for every integer `a`,
`(a : ZMod n) + 0 = (a : ZMod n)`. -/
theorem intCast_add_zero (n : ℕ) (a : ℤ) :
    (a : ZMod n) + (0 : ZMod n) = (a : ZMod n) := sorry

/-- The residue class `-((a : ZMod n))` is the additive inverse of `(a : ZMod n)`: for every
integer `a`, `-((a : ZMod n)) + (a : ZMod n) = (0 : ZMod n)`. -/
theorem intCast_neg_add (n : ℕ) (a : ℤ) :
    -((a : ZMod n)) + (a : ZMod n) = (0 : ZMod n) := sorry

end ZMod
