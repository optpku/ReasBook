/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_8_2_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_2_2
public import Mathlib.Data.ZMod.Units

/-!
# Example 6.2.1: coprime power lifting in abelian groups

Shoup, Example 6.20 (carried under this item's label `Example 6.2.1`). Theorem 2.16 shows that the
`m`th powers `(Z_n^*)^m` form a subgroup of `Z_n^*`; moreover the proof of Theorem 2.17 works for
an arbitrary abelian group `G`: for `a ∈ G` and `ℓ, m ∈ ℤ` with `gcd(ℓ, m) = 1`, if `ℓa ∈ mG` then
`a ∈ mG`.

Translation. Groups are written multiplicatively, so `ℓa` is `a ^ ℓ` and the subgroup `mG` of
`m`th powers is `ZMod.Units.mthPowerSubgroupGeneral m`, the range of the canonical power map
`zpowGroupHom m`. The general claim is the existing owner
`ZMod.Units.zpow_mem_mthPowers_general`; this file records both source clauses under the label,
including the unit-group power-lifting specialization at `(ZMod n)ˣ`, and bridges the two
power-subgroup owners `ZMod.Units.mthPowerSubgroupGeneral` and `Ch6.powSubgroup`.
-/

public section

universe u

open ZMod.Units

namespace Ch6

/-- Example 6.2.1 (1): for every `n` and `m : ℤ`, the `m`th-power subgroup `(Z_n^*)^m` of the unit
group `Z_n^* = (ZMod n)ˣ` is the bundled subgroup `ZMod.Units.mthPowerSubgroup n m`, and its
underlying set is the set of `m`th powers `{β ^ m : β ∈ Z_n^*}`. This is the subgroup assertion of
Shoup's Theorem 2.16 (project item `Theorem 2.8.1`), recorded at the `Subgroup` owner; the
membership reading is recovered through `ZMod.Units.mem_mthPowerSubgroup`. -/
theorem example_6_2_1_unit_subgroup (n : ℕ) (m : ℤ) :
    ((ZMod.Units.mthPowerSubgroup n m : Subgroup (ZMod n)ˣ) : Set (ZMod n)ˣ) =
      Set.range (fun β : (ZMod n)ˣ ↦ β ^ m) :=
  sorry

/-- Example 6.2.1 (2): in an abelian group `G`, for `a ∈ G` and `ℓ, m ∈ ℤ` with `gcd(ℓ, m) = 1`, if
the `ℓ`th power `a ^ ℓ` is an `m`th power, then `a` is an `m`th power. This is the source label
for the existing general owner `ZMod.Units.zpow_mem_mthPowers_general`, applied directly. -/
theorem example_6_2_1 {G : Type u} [CommGroup G] (a : G) (ℓ m : ℤ) (h : IsCoprime ℓ m)
    (ha : a ^ ℓ ∈ ZMod.Units.mthPowerSubgroupGeneral m) :
    a ∈ ZMod.Units.mthPowerSubgroupGeneral m :=
  sorry

/-- Example 6.2.1 (2) specialization: the power-lifting claim at the unit group
`Z_n^* = (ZMod n)ˣ`, recovered by applying the arbitrary abelian group statement to `(ZMod n)ˣ`. -/
theorem example_6_2_1_units (n : ℕ) (a : (ZMod n)ˣ) (ℓ m : ℤ) (h : IsCoprime ℓ m)
    (ha : a ^ ℓ ∈ ZMod.Units.mthPowerSubgroupGeneral m) :
    a ∈ ZMod.Units.mthPowerSubgroupGeneral m :=
  sorry

/-- Bridge: the general `m`th-power subgroup of a commutative group coincides with the `Ch6`
power subgroup `G^m` as subgroups; both are the range of the `m`th-power map. -/
theorem mthPowerSubgroupGeneral_eq_powSubgroup {G : Type u} [CommGroup G] (m : ℤ) :
    mthPowerSubgroupGeneral m = (powSubgroup m : Subgroup G) :=
  sorry

end Ch6
