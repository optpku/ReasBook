/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.Ideal.Basic

/-!
# Exercise 7.5.1: the ideals of a field

Shoup, §7.3, Exercise 7.25: if `F` is a field, then the only ideals of `F` are the zero ideal
`{0_F}` and the whole ring `F`; in mathlib terms every `I : Ideal F` satisfies `I = ⊥` or `I = ⊤`.
The reusable owner of this dichotomy is `Ideal.eq_bot_or_top` (for a division semiring), so the
declarations below are thin source-facing specializations to fields.
-/

public section

universe u

namespace Ch7

/-- Exercise 7.5.1 (printed as Exercise 7.25): if `F` is a field, the only ideals of `F` are
`{0_F}` and `F`, i.e. every ideal is `⊥` or `⊤`. -/
theorem exercise_7_5_1_eq_bot_or_top {F : Type u} [Field F] (I : Ideal F) : I = ⊥ ∨ I = ⊤ :=
  sorry

/-- Exercise 7.5.1 (printed as Exercise 7.25), membership reading: an element `x` of an ideal `I`
of a field `F` is either `0` or an element of `F` itself, i.e. lies in `⊤`. -/
theorem exercise_7_5_1_mem_eq_zero_or_mem_top {F : Type u} [Field F] (I : Ideal F) {x : F}
    (hx : x ∈ I) : x = 0 ∨ x ∈ (⊤ : Ideal F) :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.5.1, plus the source-facing bridges.
#check @Ideal.eq_bot_or_top
#check @Ideal.isSimpleOrder
#check @Ring.isField_iff_isSimpleOrder_ideal
#check @Ideal.mem_bot
#check @Ch7.exercise_7_5_1_eq_bot_or_top
#check @Ch7.exercise_7_5_1_mem_eq_zero_or_mem_top
