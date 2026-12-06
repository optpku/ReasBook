/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_7_1_UnitCRT
public import Mathlib.Data.Nat.Totient

/-!
# Remark 7.7.1: characterizing the structure of `ℤₙ*`

Shoup's source label is `Remark 7.7.1`. The remark is a forward reference: it announces that

> We are now in a position to precisely characterize the structure of the group `ℤₙ*`
> for an arbitrary integer `n > 1`.

The group is the unit group `ℤₙ* = (ZMod n)ˣ`. The characterization itself is Theorem 7.28
(cyclic for odd prime powers, the exceptional `2^e` cases), whose molecular ingredients are the
Chinese remainder isomorphism for units, the order `φ(p ^ e) = p ^ (e - 1) * (p - 1)`, and the
cyclicity statement. Those are separate source items and are not asserted here.

The remark introduces no new theorem, definition, or data: it is recorded as a labeled
comment block, and the canonical owners it points to are verified with `#check` below:

* `ZMod.chineseRemainder`: Chinese remainder isomorphism for `ZMod` itself;
* `Ch7.unitCRT`: its unit-level form `(ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ`;
* `ZMod.card_units_eq_totient`: the order `φ n` of `(ZMod n)ˣ`;
* `Nat.totient_prime_pow`: the value `φ(p ^ e) = p ^ (e - 1) * (p - 1)`;
* `IsCyclic`: the cyclicity owner used by Theorem 7.28, not asserted here.
-/

open Ch7

/-
Remark 7.7.1

The remark announces the eventual precise characterization of `ℤₙ* = (ZMod n)ˣ` for `n > 1`;
that characterization is Theorem 7.28 and is not asserted here. This block only records the
canonical owners of the ingredients: the Chinese remainder isomorphism for `ZMod` and for units,
the order `φ n` of `(ZMod n)ˣ`, the formula `φ(p ^ e) = p ^ (e - 1) * (p - 1)`, and cyclicity.
-/
#check @ZMod.chineseRemainder
#check @Ch7.unitCRT
#check @ZMod.card_units_eq_totient
#check @Nat.totient_prime_pow
#check @IsCyclic
