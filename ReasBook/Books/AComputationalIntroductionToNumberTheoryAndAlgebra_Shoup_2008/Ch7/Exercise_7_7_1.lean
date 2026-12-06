/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Exercise 7.7.1: cyclicity of the unit group `ℤₙ*`

Shoup, §7.5 "The structure of `ℤₙ*`", Exercise 7.7.1: for a positive integer `n`, the unit group
`ℤₙ* = (ZMod n)ˣ` is cyclic if and only if `n = 1`, `n = 2`, `n = 4`, `n = p ^ e`, or
`n = 2 * p ^ e`, where `p` is an odd prime and `e` is a positive integer.

The forward direction is the source-facing restriction of mathlib's `ZMod.isCyclic_units_iff`,
which also includes the branch `n = 0`; the converse is the source's "if" direction. The source
introduces no new mathematical object, so the main entry is a bridge theorem over the shipped
owners `IsCyclic` and `(ZMod n)ˣ`.
-/

/-
Exercise 7.7.1: for a positive integer `n`, the unit group `(ZMod n)ˣ` is cyclic if and only if
`n = 1`, `n = 2`, `n = 4`, `n = p ^ e`, or `n = 2 * p ^ e`, where `p` is an odd prime and `e` is
a positive integer. The reusable statement is owned by `ReasLib/NumberTheory/ZMod/Units.lean`.
-/
#check (ZMod.isCyclic_units_iff_of_pos :
  ∀ (n : ℕ), 0 < n → (IsCyclic (ZMod n)ˣ ↔
    n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ (p e : ℕ), p.Prime ∧ Odd p ∧ 0 < e ∧ (n = p ^ e ∨ n = 2 * p ^ e)))

-- Canonical mathlib owners and source-facing bridges reused by Exercise 7.7.1.
-- `ZMod.isCyclic_units_iff` is the unrestricted classification including the `n = 0` branch.
#check @ZMod.isCyclic_units_iff
#check @ZMod.isCyclic_units_one
#check @ZMod.isCyclic_units_two
#check @ZMod.isCyclic_units_four
#check @ZMod.isCyclic_units_iff_of_odd
