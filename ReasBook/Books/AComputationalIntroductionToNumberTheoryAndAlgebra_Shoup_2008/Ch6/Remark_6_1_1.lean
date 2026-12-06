/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Remark 6.1.1: additive and multiplicative notation for groups

Shoup, Remark 6.1.1 (§6.1): typically, instead of using a special symbol like `⋆` for the group
operation, one uses the usual addition `+` or multiplication `·`. The adjacent passage records
the two conventions for an abelian group written additively or multiplicatively: additively the
identity is `0`, the inverse of `a` is `-a`, and `a - b` means `a + (-b)`; multiplicatively the
identity is `1`, the inverse of `a` is `a⁻¹`, and `a / b` means `a * b⁻¹`. The remark introduces
no new mathematical object: both conventions are already carried by mathlib's additive and
multiplicative group structures, related without changing the carrier by the type tags
`Additive` and `Multiplicative`, so the labeled `#check` block below is the primary surface.
-/

public section

universe u

/-
Remark 6.1.1: for an abelian group the group operation may be written additively (`+`, identity
`0`, inverse `-a`, subtraction `a - b`) or multiplicatively (`*`, identity `1`, inverse `a⁻¹`,
division `a / b`). Both are canonical mathlib typeclasses, and `Additive`/`Multiplicative`
translate operations and constants one into the other while keeping the same carrier:
  * abelian groups: `AddCommGroup α` in additive notation, `CommGroup α` in multiplicative
    notation;
  * abelian-group notation correspondence: `AddCommGroup α` gives `CommGroup (Multiplicative α)`
    and `CommGroup α` gives `AddCommGroup (Additive α)` by instance search;
  * operation: `toMul_add` and `toAdd_mul`;
  * constant translation: `toMul_zero` and `toAdd_one`, which require only `Zero`/`One` and are
    not by themselves the group identity axioms;
  * inverse: `toMul_neg` and `toAdd_inv`;
  * subtraction/division: `toMul_sub` and `toAdd_div`.
-/
#check @AddCommGroup
#check @CommGroup
#check @Additive
#check @Multiplicative
#check @Additive.addCommGroup
#check @Multiplicative.commGroup
#check fun (α : Type u) [AddCommGroup α] ↦ (inferInstance : CommGroup (Multiplicative α))
#check fun (α : Type u) [CommGroup α] ↦ (inferInstance : AddCommGroup (Additive α))

open Additive Multiplicative

#check @toMul_add
#check @toAdd_mul
#check @toMul_zero
#check @toAdd_one
#check @toMul_neg
#check @toAdd_inv
#check @toMul_sub
#check @toAdd_div

end
