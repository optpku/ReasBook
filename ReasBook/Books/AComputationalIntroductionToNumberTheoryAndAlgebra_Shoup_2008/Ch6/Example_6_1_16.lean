/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.ZMod.TrivialGroup

/-!
# Example 6.1.16

Shoup, Example 6.15 (§6.1): the order of the additive group `Z_n` is `n`; and if `n = 1`, then
`Z_n` is the trivial group.

Translation dictionary used below:
* the source's additive group `Z_n` is mathlib's `ZMod n` read through its `AddCommGroup`
  structure;
* the source's "order" of a finite group is `Nat.card`;
* the source's "trivial group" is the predicate `ZMod.IsTrivialAddGroup`, i.e. the
  single-element condition `Subsingleton` on the carrier `ZMod n`.

The source's two clauses are kept as two atomic entries: clause (1) is mathlib's `Nat.card_zmod`,
and clause (2) is only the stated direction `n = 1 ⇒ Z_n` is trivial.
-/

public section

/- Example 6.1.16 (1): the order of the additive group `Z_n = ZMod n` is `n`, read as
`Nat.card (ZMod n) = n`, with no finiteness hypothesis. -/
#check (Nat.card_zmod : ∀ n : ℕ, Nat.card (ZMod n) = n)

/- Example 6.1.16 (2): if `n = 1`, then the additive group `Z_n = ZMod n` is the trivial group,
in the sense of `ZMod.IsTrivialAddGroup`. -/
#check (ZMod.isTrivialAddGroup : ∀ n : ℕ, n = 1 → ZMod.IsTrivialAddGroup n)

end
