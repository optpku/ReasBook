/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Definition 7.1.7: additive subgroups of a ring

Shoup, §7.1: a ring `R` is in particular an abelian group under addition, and a subgroup of that
additive group is called an *additive subgroup* of `R`.

The canonical mathlib owner of "subgroup of the additive group of `R`" is `AddSubgroup R`: since
`[CommRing R]` (the Chapter 7 convention, Definition 7.1.1) provides the additive group instance,
`AddSubgroup R` is exactly the source notion. Members are closed under `0`, `+`, and `-`
(`AddSubgroup.zero_mem`, `AddSubgroup.add_mem`, `AddSubgroup.neg_mem`), and every subring yields
an additive subgroup through the map `Subring.toAddSubgroup` with membership characterized by
`Subring.mem_toAddSubgroup`. No new owner or alias is introduced; the labeled entry is a `#check`
surface.
-/

-- Definition 7.1.7: an additive subgroup of a ring R is a subgroup of R's additive group, that is
-- mathlib's `AddSubgroup R`; closure under 0, addition, and negation; subrings give examples.
#check @AddSubgroup
#check @AddSubgroup.zero_mem
#check @AddSubgroup.add_mem
#check @AddSubgroup.neg_mem
#check @Subring.toAddSubgroup
#check @Subring.mem_toAddSubgroup
