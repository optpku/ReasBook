/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Example 6.1.15: naming the group by its carrier

Shoup, Example 6.1.15 (§6.1): a group is a carrier set together with a binary operation, but the
operation is usually implicit from context, so by abuse of notation the carrier `G` itself is called
the group. Concretely, `ℤ` and `Z_n` are the abelian groups with addition as operation, while
`Z_n^*` is the abelian group with multiplication as operation.

Translation dictionary used below:
* the source's `Z_n` is mathlib's `ZMod n`, and `Z_n^*` is mathlib's group of units `(ZMod n)ˣ`;
* "the operation is implicit from context" is mathlib's typeclass resolution: the carrier type
  determines the canonical operation instance, so `AddCommGroup ℤ`, `AddCommGroup (ZMod n)`, and
  `CommGroup (ZMod n)ˣ` are obtained by `inferInstance`;
* the multiplicative identity of the unit group is `1 ∈ (ZMod n)ˣ`, and the multiplication of units
  is the ambient multiplication of `ZMod n`.

No new carrier, structure, or instance is introduced; this is canonical reuse.
-/

public section

/-
Example 6.1.15: `ℤ` is the abelian group with addition as its binary operation; the operation is
the canonical additive typeclass instance `Int.instAddCommGroup`.
-/
#check (@Int.instAddCommGroup : AddCommGroup ℤ)

section

variable (n : ℕ)

/-
Example 6.1.15: `Z_n = ZMod n` is the abelian group with addition as its binary operation; the
operation is the canonical additive typeclass instance determined by the carrier.
-/
#check ((inferInstance : AddCommGroup (ZMod n)) : AddCommGroup (ZMod n))

/-
Example 6.1.15: `Z_n^* = (ZMod n)ˣ` is the abelian group with multiplication as its binary
operation, inherited from the multiplication of `ZMod n`.
-/
#check ((inferInstance : CommGroup (ZMod n)ˣ) : CommGroup (ZMod n)ˣ)

end

end
