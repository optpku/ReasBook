/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic

/-!
# Notation 6.1.4: additive notation for a generic abelian group

Shoup, Notation 6.1.4 (§6.1): for a particular, concrete abelian group the natural notation is
clear (addition for `ℤ` and `ZMod n`, multiplication for the units `(ZMod n)ˣ`), but for a
"generic" abelian group the choice is largely a matter of taste. By convention, a "generic"
abelian group is written additively, unless otherwise specified.

Translation: Chapter 6 identifies an abelian group with `AddCommGroup G` and, following this
convention, writes the operation `a + b`, the identity `0`, the inverse `-a`, the difference
`a - b` with `sub_eq_add_neg : a - b = a + -b`, and the integer multiple `k • a` (`zsmul`).
A group written multiplicatively is a `CommGroup G`; the type tag `Additive G` carries the
dictionary between the two spellings, with `Additive.addCommGroup` turning a `CommGroup G`
into an `AddCommGroup (Additive G)`. The concrete examples named by the source are recorded
below as instance facts: `ℤ` and `ZMod n` carry an `AddCommGroup` structure, and the units
`(ZMod n)ˣ` carry a `CommGroup` structure.

Every clause only identifies an existing canonical notion, so this item is a labeled `#check`
block: no new owner, alias, or notation is introduced (`+`, `0`, `-`, and `•` already carry the
source's meaning).
-/

public section

universe u

/- Notation 6.1.4: a "generic" abelian group is an `AddCommGroup G`, written additively: the
operation is `+`, the identity `0`, the inverse of `a` is `-a`, and `a - b` is `a + -b`. -/
#check @AddCommGroup
#check @add_assoc
#check @zero_add
#check @add_zero
#check @add_neg_cancel
#check @neg_add_cancel
#check @add_comm
#check @sub_eq_add_neg

/- Notation 6.1.4: the integer multiple `k • a` in an additive group. -/
#check @one_zsmul
#check @neg_zsmul
#check @zsmul_neg'
#check @zsmul_add

/- Notation 6.1.4: a group written multiplicatively is a `CommGroup G`; the `Additive` tag
converts it to the additive interface, including its operation and carrier maps. -/
#check @CommGroup
#check @Additive
#check @Additive.addCommGroup
#check @Additive.ofMul
#check @Additive.toMul
#check @ofMul_mul
#check @toMul_add

/- Notation 6.1.4: the concrete examples of the source, `ℤ` and `ZMod n` written additively and
the units `(ZMod n)ˣ` written multiplicatively, as instance facts. -/
#check (inferInstance : AddCommGroup ℤ)
#check (inferInstance : AddCommGroup (ZMod 5))
#check (inferInstance : CommGroup (ZMod 5)ˣ)

end
