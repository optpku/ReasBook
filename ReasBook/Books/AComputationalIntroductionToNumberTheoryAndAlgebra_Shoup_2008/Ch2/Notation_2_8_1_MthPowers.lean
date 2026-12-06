/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# The set of `m`th powers in the unit group `Z_n^*`

The source fixes, for each integer `m`, the notation `(Z_n^*)^m` for the set of `m`th powers in
the unit group `Z_n^*` of the residue ring `Z_n`:

`(Z_n^*)^m := { β^m : β ∈ Z_n^* }`.

The residue ring `Z_n` is `ZMod n` and its unit group `Z_n^*` is `(ZMod n)ˣ`. The defining
description is the range of the `m`th-power endomorphism `β ↦ β^m` of the unit group, whose
canonical mathlib owner is `MonoidHom.mrange (zpowGroupHom m)`. Because `(ZMod n)ˣ` is a
commutative group, that range is a `Submonoid (ZMod n)ˣ`, and its closure of the bundled
object is exactly what the later `m`th-power items in Section 2.8 use.

This module is foundation-level: the reusable owner `ZMod.Units.mthPowers` and its companion API
(membership, the set-coercion bridge, the witness `1`, the membership constructor, and the
minimality/universal property) live here so that later items import just this module instead of
restating the set of powers. The source's bare exponent-with-set notation is deliberately not
turned into a Lean notation; the named owner is the vocabulary.
-/

namespace ZMod.Units

public section

/-- The set of `m`th powers `(Z_n^*)^m` in the unit group `Z_n^*`, i.e.
`{ β^m : β ∈ Z_n^* }`, owned by the range of the `m`th-power endomorphism `β ↦ β^m` of the unit
group `(ZMod n)ˣ`. The exponent is an integer, matching the source's "for each integer `m`". -/
def mthPowers (n : ℕ) (m : ℤ) : Submonoid (ZMod n)ˣ :=
  MonoidHom.mrange (zpowGroupHom m)

/-- The defining membership criterion of the set of `m`th powers: a unit `α` lies in
`(Z_n^*)^m` exactly when `α = β^m` for some `β ∈ Z_n^*`, the source's set-builder reading
`{ β^m : β ∈ Z_n^* }`. -/
theorem mem_mthPowers {n : ℕ} {m : ℤ} {α : (ZMod n)ˣ} :
    α ∈ mthPowers n m ↔ ∃ β : (ZMod n)ˣ, β ^ m = α :=
  sorry

/-- The source's raw set notation for the `m`th powers: the underlying set of the bundled submonoid
`(Z_n^*)^m` is `{ β^m : β ∈ Z_n^* }`, the range of the power map `β ↦ β^m`. -/
theorem coe_mthPowers (n : ℕ) (m : ℤ) :
    (mthPowers n m : Set (ZMod n)ˣ) = Set.range (fun β : (ZMod n)ˣ ↦ β ^ m) :=
  sorry

/-- The source's observation that the set of `m`th powers is non-empty: the unit `1 = [1]` is the
`m`th power of `1`, so `[1] ∈ (Z_n^*)^m` for every integer `m`. -/
theorem one_mem_mthPowers {n : ℕ} (m : ℤ) : (1 : (ZMod n)ˣ) ∈ mthPowers n m :=
  sorry

/-- The membership constructor for the set of `m`th powers: every `β^m` with `β ∈ Z_n^*` is an
element of `(Z_n^*)^m`; the source-faithful "it is the set of `β^m`" direction. -/
theorem pow_mem_mthPowers {n : ℕ} {m : ℤ} (β : (ZMod n)ˣ) : β ^ m ∈ mthPowers n m :=
  sorry

/-- The minimality/universal property of the set of `m`th powers: a submonoid `S` of `Z_n^*` that
contains every `β^m` contains `(Z_n^*)^m`, so `(Z_n^*)^m` is the smallest submonoid of `Z_n^*`
containing all the `m`th powers. -/
theorem mthPowers_le {n : ℕ} {m : ℤ} {S : Submonoid (ZMod n)ˣ}
    (h : ∀ β : (ZMod n)ˣ, β ^ m ∈ S) : mthPowers n m ≤ S :=
  sorry

end

end ZMod.Units
