/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Example 7.1.8: characteristic of `ℤ`, `ZMod n`, and a product

Shoup, Example 7.9 (carried under this item's label `Example 7.1.8`): the ring `ℤ` has
characteristic zero, `ZMod n` (the source's `ℤₙ`) has characteristic `n`, and
`ℤ_{n₁} × ℤ_{n₂}` has characteristic `lcm(n₁, n₂)`.

Translation: the source's "characteristic" is the exponent of the additive group, formalized by
mathlib's canonical `ringChar` (the additive order of `1`). The three displayed clauses become the
atomic bridge lemmas `example_7_1_8_int_ringChar`, `example_7_1_8_zmod_ringChar`, and
`example_7_1_8_prod_ringChar`, with `example_7_1_8_zmod_prod_ringChar` recovering the source's
literal `ℤ_{n₁} × ℤ_{n₂}` form from the general product clause. No new owner is introduced; all
values reuse the shipped `ringChar`/`CharP`/`CharZero` API.
-/

public section

universe u v

namespace Ch7

/-- Example 7.1.8 (1): the ring `ℤ` has characteristic zero, i.e. the exponent of its additive
group is `0`. -/
theorem example_7_1_8_int_ringChar : ringChar ℤ = 0 :=
  sorry

/-- Example 7.1.8 (2): the ring `ZMod n` (the source's `ℤₙ`) has characteristic `n`, i.e. the
additive order of `1` in `ZMod n` is `n`. -/
theorem example_7_1_8_zmod_ringChar (n : ℕ) : ringChar (ZMod n) = n :=
  sorry

/-- Example 7.1.8 (3): the characteristic of a product of rings `R × S` is the least common
multiple of the characteristics of the factors, `ringChar (R × S) = Nat.lcm (ringChar R) (ringChar S)`.
This general form is the canonical `ringChar`/`CharP` owner layer; the source's concrete
`ℤ_{n₁} × ℤ_{n₂}` reading is recovered by `example_7_1_8_zmod_prod_ringChar`. -/
theorem example_7_1_8_prod_ringChar {R : Type u} {S : Type v} [NonAssocSemiring R]
    [NonAssocSemiring S] :
    ringChar (R × S) = Nat.lcm (ringChar R) (ringChar S) :=
  sorry

/-- Example 7.1.8 (4), source-literal companion: the product `ZMod n₁ × ZMod n₂` (the source's
`ℤ_{n₁} × ℤ_{n₂}`) has characteristic `lcm(n₁, n₂)`. This is the bridge from the general product
clause `example_7_1_8_prod_ringChar` via the values `ringChar (ZMod n) = n`. -/
theorem example_7_1_8_zmod_prod_ringChar (n₁ n₂ : ℕ) :
    ringChar (ZMod n₁ × ZMod n₂) = Nat.lcm n₁ n₂ :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.1.8, plus the source-facing bridge lemmas.
#check @ringChar
#check @ringChar.eq
#check @ZMod.ringChar_zmod_n
#check @Ch7.example_7_1_8_int_ringChar
#check @Ch7.example_7_1_8_zmod_ringChar
#check @Ch7.example_7_1_8_prod_ringChar
#check @Ch7.example_7_1_8_zmod_prod_ringChar
