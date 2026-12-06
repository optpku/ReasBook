/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_2_2
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Example 6.2.7: the power subgroups `(Z*_15)^m` of the unit group `Z*_15`

Reusable foundation for Shoup, Example 6.26 (carried under this item's label
`Example 6.2.7`). The source's `m`-th power set `(Z*_15)^m := {β^m : β ∈ Z*_15}` is the image of
the canonical `m`-th power map `β ↦ β^m` on the unit group `G = Z*_15`, which mathlib owns as
`zpowGroupHom m : (ZMod 15)ˣ →* (ZMod 15)ˣ`. Its image is the subgroup `(zpowGroupHom m).range`,
named here `powSubgroupFifteen m`. The membership and raw set readings of the source's set-builder
notation are the companion `powSubgroup_mem` and `powSubgroup_coe`.
-/

public section

namespace Ch6

/-- The `m`-th power subgroup `(Z*_15)^m := {β^m : β ∈ Z*_15}` of the group `G = Z*_15` of units
modulo `15`, for an integer exponent `m`. It is the image of the canonical `m`-th power map
`β ↦ β^m`, which mathlib provides as the monoid homomorphism `zpowGroupHom m`. -/
def powSubgroupFifteen (m : ℤ) : Subgroup (ZMod 15)ˣ :=
  powSubgroup (G := (ZMod 15)ˣ) m

/-- Membership criterion for `powSubgroupFifteen m`: an element `x` of `Z*_15` lies in `(Z*_15)^m` exactly
when `x = β^m` for some `β ∈ Z*_15`, the source's set-builder reading `{β^m : β ∈ Z*_15}`. -/
theorem powSubgroupFifteen_mem (m : ℤ) (x : (ZMod 15)ˣ) :
    x ∈ powSubgroupFifteen m ↔ ∃ β : (ZMod 15)ˣ, β ^ m = x :=
  sorry

/-- Raw set reading of `powSubgroupFifteen m`: the underlying set of `(Z*_15)^m` is the range of the map
`β ↦ β^m`, i.e. the source's set `{β^m : β ∈ Z*_15}`. -/
theorem powSubgroupFifteen_coe (m : ℤ) :
    (powSubgroupFifteen m : Set (ZMod 15)ˣ) = Set.range (fun β : (ZMod 15)ˣ ↦ β ^ m) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Example 6.2.7: the `m`-th power map `β ↦ β^m` on a
-- commutative group, its image/range subgroup, and the general subgroup-map owner.
#check @zpowGroupHom
#check @zpowGroupHom_apply
#check @MonoidHom.range
#check @MonoidHom.mem_range
#check @Subgroup.map
#check @MonoidHom.range_eq_map
