/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Power lifting from a coprime exponent in a commutative group

This module records the reusable core behind Shoup's Theorem 2.17 (item `Theorem 2.8.2`): in a
commutative group `G`, the `m`th-power set is the range `MonoidHom.mrange (zpowGroupHom m)` of the
`m`th-power endomorphism `x ↦ x ^ m`, and membership in it is stable under taking `ℓ`th powers
whenever `ℓ` and `m` are coprime.

The statement is purely mathematical and independent of residue rings, so later items (for
instance the arbitrary-abelian-group remark in Section 6) can import this module directly instead
of the `ZMod`-specific item file. Everything here is stated for a general `CommGroup G`; the
`(Z_n^*)`-specialized form is a thin specialization in the item file `Theorem_2_8_2.lean`.
-/

namespace ZMod.Units

public section

universe u

variable {G : Type u} [CommGroup G]

/-- Shoup's coprime power-lifting fact in an arbitrary commutative group: for coprime exponents
`ℓ`, `m`, if the `ℓ`th power of `α` is an `m`th power, then `α` itself is an `m`th power. This is
the general-group form of the argument that the source records for `(Z_n^*)` (and reuses for
abelian groups in Section 6). -/
theorem zpow_mem_mthPowers_general {ℓ m : ℤ} (h : IsCoprime ℓ m) {α : G}
    (hα : α ^ ℓ ∈ MonoidHom.mrange (zpowGroupHom m)) :
    α ∈ MonoidHom.mrange (zpowGroupHom m) :=
  sorry

/-- The two-directional form of `zpow_mem_mthPowers_general`: for coprime exponents `ℓ`, `m`, an
element is an `m`th power exactly when its `ℓ`th power is. The forward direction is the
power-lifting content; the reverse direction is closure of the `m`th-power set under `ℓ`th powers,
supplied here so downstream rewriting can use both directions. -/
theorem zpow_mem_mthPowers_general_iff {ℓ m : ℤ} (h : IsCoprime ℓ m) {α : G} :
    α ^ ℓ ∈ MonoidHom.mrange (zpowGroupHom m) ↔ α ∈ MonoidHom.mrange (zpowGroupHom m) :=
  sorry

end

end ZMod.Units
