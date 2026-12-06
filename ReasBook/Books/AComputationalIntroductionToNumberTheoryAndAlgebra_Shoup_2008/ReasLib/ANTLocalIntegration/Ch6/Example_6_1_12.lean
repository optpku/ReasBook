/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Example 6.1.12: finite bit strings under concatenation

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 146.



Translation dictionary: a finite bit string is a `List Bool`, an unbounded sequence of bits (not a
fixed-length `Ch6.BitString n`, which is the carrier of Example 6.1.10). Concatenation is `++`,
equivalently additive `+` on the free additive monoid `FreeAddMonoid Bool` from mathlib, via
`FreeAddMonoid.ofList`; its addition is concatenation by `FreeAddMonoid.ofList_append`. The empty
string is `[]`, equivalently `0`. All theorems below are stated on `FreeAddMonoid Bool`.
-/

public section

namespace Ch6

/-- Example 6.1.12 (1): the concatenation of finite bit strings is associative, equivalently
`(x + y) + z = x + (y + z)` under the additive translation. -/
theorem finiteBitStrings_add_assoc (x y z : FreeAddMonoid Bool) :
    (x + y) + z = x + (y + z) :=
  sorry

/-- Example 6.1.12 (2): the empty bit string acts as a left identity for concatenation,
`[] ++ x = x`, equivalently `0 + x = x`. -/
theorem finiteBitStrings_zero_add (x : FreeAddMonoid Bool) : 0 + x = x :=
  sorry

/-- Example 6.1.12 (3): the empty bit string acts as a right identity for concatenation,
`x ++ [] = x`, equivalently `x + 0 = x`. -/
theorem finiteBitStrings_add_zero (x : FreeAddMonoid Bool) : x + 0 = x :=
  sorry

/-- Example 6.1.12 (4): the empty bit string has an additive inverse (itself) under
concatenation, the sole exception to the failure of inverses. -/
theorem finiteBitStrings_zero_isAddUnit : IsAddUnit (0 : FreeAddMonoid Bool) :=
  sorry

/-- Example 6.1.12 (5): a finite bit string under concatenation has an additive inverse if and
only if it is the empty string, `IsAddUnit x ↔ x = 0`. In particular the empty string is the sole
bit string with an inverse. -/
theorem finiteBitStrings_isAddUnit_iff (x : FreeAddMonoid Bool) :
    IsAddUnit x ↔ x = 0 :=
  sorry

/-- Example 6.1.12 (6): the concatenation of finite bit strings is not commutative: the one-bit
strings `ofList [false]` and `ofList [true]` concatenate to different strings in the two orders. -/
theorem finiteBitStrings_add_not_comm :
    FreeAddMonoid.ofList [false] + FreeAddMonoid.ofList [true] ≠
      FreeAddMonoid.ofList [true] + FreeAddMonoid.ofList [false] :=
  sorry

/-- Example 6.1.12 (7): the set of finite bit strings under concatenation does not form an abelian
group. Bare existence of an `AddCommGroup (FreeAddMonoid Bool)` is not the source claim, since the
carrier can be transported from `ℤ`; the statement fixes the canonical concatenation addition on
`FreeAddMonoid Bool` and asserts that no additive commutative group structure has that same
addition. -/
theorem finiteBitStrings_not_addCommGroup :
    ¬ ∃ inst : AddCommGroup (FreeAddMonoid Bool),
        inst.toAddMonoid = (inferInstance : AddMonoid (FreeAddMonoid Bool)) :=
  sorry

end Ch6

end
