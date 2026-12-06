/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-!
# Notation 2.8.1: the set of `m`th powers `(Z_n^*)^m`

The source writes, for each integer `m`,
`(Z_n^*)^m := { β^m : β ∈ Z_n^* }`, the set of `m`th powers in the unit group `Z_n^*` of the
residue ring `Z_n`, and observes that this set is non-empty because it contains `[1]`.

Translation: the residue ring `Z_n` is `ZMod n` and its unit group `Z_n^*` is `(ZMod n)ˣ`. The
canonical owner of the defining description is the range of the `m`th-power endomorphism
`β ↦ β^m` of the unit group, `MonoidHom.mrange (zpowGroupHom m)`; the reusable item-owned owner
built on it is `ZMod.Units.mthPowers` in `Ch2.Notation_2_8_1_MthPowers`, together with its
membership, set-coercion, nonemptiness, membership-constructor, and minimality companions.

This target file records the labeled source-facing entry once, as the flat owner `mthPowers`
together with a labeled `#check` block; the raw set shape `{ β^m : β ∈ Z_n^* }` is recovered by
`ZMod.Units.coe_mthPowers` and `ZMod.Units.mem_mthPowers`, and the source's nonemptiness remark is
`ZMod.Units.one_mem_mthPowers`.
-/

public section

/-- Notation 2.8.1: for each integer `m`, the set `(Z_n^*)^m := { β^m : β ∈ Z_n^* }` of `m`th
powers in the unit group `Z_n^*` of the residue ring `Z_n = ZMod n`, owned by the range of the
`m`th-power endomorphism `β ↦ β^m` of `(ZMod n)ˣ`. The raw set-builder reading is recovered by
`ZMod.Units.mem_mthPowers` and `ZMod.Units.coe_mthPowers`, and the source's observation that the
set is non-empty because it contains `[1]` is `ZMod.Units.one_mem_mthPowers`. -/
def mthPowers (n : ℕ) (m : ℤ) : Submonoid (ZMod n)ˣ :=
  ZMod.Units.mthPowers n m

/-- The target-level owner `mthPowers` agrees with the reusable item-owned owner: the flat
source-facing spelling unfolds to `ZMod.Units.mthPowers`, the range of the `m`th-power endomorphism
of `(ZMod n)ˣ`. -/
theorem mthPowers_def (n : ℕ) (m : ℤ) :
    mthPowers n m = ZMod.Units.mthPowers n m :=
  sorry

end

-- Canonical mathlib owners underlying Notation 2.8.1: the residue ring `Z_n`, its unit group
-- `Z_n^*`, the iterated-power endomorphisms, and the range of a monoid homomorphism together with
-- its membership and set-coercion API; then the item-owned power-set owner and its companions.
#check ZMod
#check zpowGroupHom
#check powMonoidHom
#check MonoidHom.mrange
#check MonoidHom.mem_mrange
#check MonoidHom.coe_mrange
#check mthPowers
#check mthPowers_def
#check ZMod.Units.mem_mthPowers
#check ZMod.Units.coe_mthPowers
#check ZMod.Units.one_mem_mthPowers
