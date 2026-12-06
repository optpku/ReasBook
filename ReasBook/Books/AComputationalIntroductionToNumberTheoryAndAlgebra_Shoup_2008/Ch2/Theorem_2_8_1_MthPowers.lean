/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The `m`th powers of a commutative group form a subgroup

This module records the reusable group-theoretic core behind Shoup's Theorem 2.16 (item
`Theorem 2.8.1`): in a commutative group `G`, for each integer `m` the set of `m`th powers
`{ β^m : β ∈ G }` is a subgroup of `G`, and it is in particular closed under inversion,
closed under multiplication, and saturated in the sense that an `m`th power times a non-`m`th
power is never an `m`th power.

The set of `m`th powers is the range `MonoidHom.mrange (zpowGroupHom m)` of the `m`th-power
endomorphism `x ↦ x ^ m`; the commutative-group form of the `m`th-power subgroup owner and its
three closure laws live here. The statement is independent of residue rings, so later items can
import this module directly instead of the `ZMod`-specific item file. The `(Z_n^*)`-specialized
form is a thin specialization in the item file `Theorem_2_8_1.lean`.

The declaration names carry a `General` suffix because the source-facing subgroup owner for
`Z_n^*` is the specialization `ZMod.Units.mthPowerSubgroup` in the item file `Theorem_2_8_1.lean`.
-/

namespace ZMod.Units

@[expose] public section

universe u

variable {G : Type u} [CommGroup G]

/-- The subgroup of `m`th powers of a commutative group `G`: the range of the `m`th-power
endomorphism `zpowGroupHom m`. -/
def mthPowerSubgroupGeneral (m : ℤ) : Subgroup G where
  carrier := ((MonoidHom.mrange (zpowGroupHom m) : Submonoid G) : Set G)
  one_mem' := (MonoidHom.mrange (zpowGroupHom m)).one_mem
  mul_mem' := fun _ _ => by
      apply (MonoidHom.mrange (zpowGroupHom m)).mul_mem <;> assumption
  inv_mem' := fun _ => by
      rename_i a ha
      change ∃ y : G, y ^ m = a at ha
      obtain ⟨y, hy⟩ := ha
      change ∃ z : G, z ^ m = a⁻¹
      exact ⟨y⁻¹, by rw [inv_zpow, hy]⟩

/-- The defining membership criterion of the subgroup of `m`th powers: an element of a commutative
group lies in the `m`th-power subgroup exactly when it is the `m`th power of some element. -/
theorem mem_mthPowerSubgroupGeneral {m : ℤ} {α : G} :
    α ∈ mthPowerSubgroupGeneral m ↔ ∃ β : G, β ^ m = α :=
  sorry

/-- The underlying set of the subgroup of `m`th powers is the range of the power map `β ↦ β^m`. -/
theorem coe_mthPowerSubgroupGeneral (m : ℤ) :
    ((mthPowerSubgroupGeneral m : Subgroup G) : Set G) = Set.range (fun β : G ↦ β ^ m) :=
  sorry

/-- Closure of the set of `m`th powers under inversion: if `α` is an `m`th power, then so is
`α⁻¹`. This is the group-theoretic content of Shoup's Theorem 2.16 (i). -/
theorem inv_mem_mthPowersGeneral {m : ℤ} {α : G} (hα : α ∈ MonoidHom.mrange (zpowGroupHom m)) :
    α⁻¹ ∈ MonoidHom.mrange (zpowGroupHom m) :=
  sorry

/-- Closure of the set of `m`th powers under multiplication: if `α` and `β` are `m`th powers, then
so is `α * β`. This is the group-theoretic content of Shoup's Theorem 2.16 (ii). -/
theorem mul_mem_mthPowersGeneral {m : ℤ} {α β : G}
    (hα : α ∈ MonoidHom.mrange (zpowGroupHom m))
    (hβ : β ∈ MonoidHom.mrange (zpowGroupHom m)) :
    α * β ∈ MonoidHom.mrange (zpowGroupHom m) :=
  sorry

/-- Saturation of the set of `m`th powers: if `α` is an `m`th power and `β` is not, then `α * β`
is not an `m`th power. This is the group-theoretic content of Shoup's Theorem 2.16 (iii); the
argument uses commutativity, writing `β = α⁻¹ * (α * β)`. -/
theorem mul_notMem_mthPowersGeneral {m : ℤ} {α β : G}
    (hα : α ∈ MonoidHom.mrange (zpowGroupHom m))
    (hβ : β ∉ MonoidHom.mrange (zpowGroupHom m)) :
    α * β ∉ MonoidHom.mrange (zpowGroupHom m) :=
  sorry

end

end ZMod.Units
