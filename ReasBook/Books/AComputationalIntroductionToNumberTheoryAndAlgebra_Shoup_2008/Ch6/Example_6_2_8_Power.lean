/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Example 6.2.8: the power subgroups `(Z*_5)^m` of the unit group `Z*_5`

Reusable foundation for Shoup, Example 6.27 (carried under this item's label `Example 6.2.8`).
The source's `m`-th power set `(Z*_5)^m := {β^m : β ∈ Z*_5}` is the image of the canonical `m`-th
power map `β ↦ β^m` on the unit group `G = Z*_5 = (ZMod 5)ˣ`, which mathlib owns as
`zpowGroupHom m : (ZMod 5)ˣ →* (ZMod 5)ˣ`. Its image is the subgroup `(zpowGroupHom m).range`,
named here `powSubgroupFive m`. The membership and raw set readings of the source's set-builder
notation are the companion `powSubgroupFive_mem` and `powSubgroupFive_coe`.

The residue classes `[1]`, `[2]`, `[4]`, `[-1]` of the source are the concrete units
`one5`, `two5`, `four5`, `negOne5` built from `ZMod.unitOfCoprime`.
-/

public section

namespace Ch6

/-- The residue class `[1]` of `Z*_5`, as the unit `(1 : (ZMod 5)ˣ)` of `ZMod 5`. -/
def one5 : (ZMod 5)ˣ := ZMod.unitOfCoprime 1 (by decide)

/-- The residue class `[2]` of `Z*_5`, as a unit of `ZMod 5`. -/
def two5 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- The residue class `[4]` of `Z*_5`, as a unit of `ZMod 5`. -/
def four5 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by decide)

/-- The residue class `[-1]` of `Z*_5`, as the negative of the unit `[1]` of `ZMod 5`. -/
def negOne5 : (ZMod 5)ˣ := -one5

/-- The `m`-th power subgroup `(Z*_5)^m := {β^m : β ∈ Z*_5}` of the group `G = Z*_5` of units
modulo `5`, for an integer exponent `m`. It is the image of the canonical `m`-th power map
`β ↦ β^m`, which mathlib provides as the monoid homomorphism `zpowGroupHom m`. -/
def powSubgroupFive (m : ℤ) : Subgroup (ZMod 5)ˣ :=
  (zpowGroupHom m).range

/-- Membership criterion for `powSubgroupFive m`: an element `x` of `Z*_5` lies in `(Z*_5)^m`
exactly when `x = β^m` for some `β ∈ Z*_5`, the source's set-builder reading
`{β^m : β ∈ Z*_5}`. -/
theorem powSubgroupFive_mem (m : ℤ) (x : (ZMod 5)ˣ) :
    x ∈ powSubgroupFive m ↔ ∃ β : (ZMod 5)ˣ, β ^ m = x :=
  sorry

/-- Raw set reading of `powSubgroupFive m`: the underlying set of `(Z*_5)^m` is the range of the
map `β ↦ β^m`, i.e. the source's set `{β^m : β ∈ Z*_5}`. -/
theorem powSubgroupFive_coe (m : ℤ) :
    (powSubgroupFive m : Set (ZMod 5)ˣ) = Set.range (fun β : (ZMod 5)ˣ ↦ β ^ m) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by the `(Z*_5)^m` foundation: the `m`-th power map `β ↦ β^m` on a
-- commutative group and its image/range subgroup, plus the concrete-unit owner `unitOfCoprime`.
#check @zpowGroupHom
#check @zpowGroupHom_apply
#check @MonoidHom.range
#check @MonoidHom.mem_range
#check @ZMod.unitOfCoprime
#check @ZMod.coe_unitOfCoprime
