/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_8_Power

/-!
# Example 6.5.10: `Z*_5` is cyclic with generator `[2]`

Source: Shoup, Example 6.61, §6.5 Cyclic groups (carried under this item's label
`Example 6.5.10`): the unit group `Z*_5 = (ZMod 5)ˣ` is cyclic, `[2]` is a generator, and
`[2]^2 = [4] = [-1]`, `[2]^3 = [-2]`, `[2]^4 = [1]`.

The residue classes `[1]`, `[2]`, `[4]`, `[-1]` are the concrete units `Ch6.one5`, `Ch6.two5`,
`Ch6.four5`, `Ch6.negOne5` of `Ch6/Example_6_2_8_Power.lean`. "`[2]` generates `Z*_5`" is
stated with the canonical generator predicate `Subgroup.zpowers Ch6.two5 = ⊤`, and cyclicity is
the companion `IsCyclic (ZMod 5)ˣ` (mathlib also has it as an instance via
`ZMod.unitsCyclic`). The displayed computations are atomic power equalities in the group
`(ZMod 5)ˣ`.
-/

public section

namespace Ch6

/-- Example 6.5.10: the unit group `Z*_5 = (ZMod 5)ˣ` is cyclic, and the residue class `[2]`,
i.e. the unit `Ch6.two5`, is a generator: `Subgroup.zpowers Ch6.two5 = ⊤`. -/
theorem two5_generates : Subgroup.zpowers two5 = ⊤ :=
  sorry

/-- Example 6.5.10: cyclicity of `Z*_5`, the group `(ZMod 5)ˣ` of units modulo `5`. -/
theorem isCyclic_zmodFive_units : IsCyclic (ZMod 5)ˣ :=
  sorry

/-- Example 6.5.10: `[2]^2 = [4]`, i.e. `Ch6.two5 ^ 2 = Ch6.four5` in `Z*_5`. -/
theorem two5_sq_nat : two5 ^ 2 = four5 :=
  sorry

/-- Example 6.5.10: `[2]^2 = [-1]`, i.e. `Ch6.two5 ^ 2 = Ch6.negOne5` in `Z*_5`. -/
theorem two5_sq_eq_negOne : two5 ^ 2 = negOne5 :=
  sorry

/-- Example 6.5.10: `[2]^3 = [-2]`, i.e. `Ch6.two5 ^ 3 = -Ch6.two5` in `Z*_5`. -/
theorem two5_cube : two5 ^ 3 = -two5 :=
  sorry

/-- Example 6.5.10: `[2]^4 = [1]`, i.e. `Ch6.two5 ^ 4 = Ch6.one5` in `Z*_5`. -/
theorem two5_four : two5 ^ 4 = one5 :=
  sorry

end Ch6

end
