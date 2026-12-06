/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_7_Addition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_5_7

/-!
# Remark 7.5.6: the additive structure of `E = ZMod 2[X]/(X ^ 2 + X + 1)`

Shoup, Example 7.40 (source lines ~11319-11321), carried under this item's label `Remark 7.5.6`:

> Note that `00` acts as the additive identity for `E`, and that as an additive group, `E` is
> isomorphic to the additive group `Z₂ × Z₂`.

The carrier `E := Example_7_5_7.E`, the named element `00 := e00`, the pointwise identity law, and
the concrete additive equivalence `toProd : E ≃+ (ZMod 2 × ZMod 2)` are all owned by the reusable
foundation module `Ch7.Example_7_5_7_Addition`; this file only records the remark's two clauses as
a labeled identity theorem and a labeled concrete additive equivalence over those owners.
-/

public section

namespace Ch7

/-- **Remark 7.5.6** (1): the named element `00 := [0]f` acts as the additive identity for
`E := ZMod 2[X]/(X ^ 2 + X + 1)`, i.e. `x + 00 = x` for every `x : E`. -/
theorem remark_7_5_6_e00_add_identity (x : Example_7_5_7.E) :
    x + Example_7_5_7.e00 = x :=
  sorry

/-- **Remark 7.5.6** (2): as an additive group, `E := ZMod 2[X]/(X ^ 2 + X + 1)` is isomorphic to
the additive group `ZMod 2 × ZMod 2 = Z₂ × Z₂`, realized concretely by the additive equivalence
`remark_7_5_6_addEquivProd`, which is the `(coeff 0, coeff 1)` reading
`Example_7_5_7.toProd` of the canonical degree-`< 2` representative. -/
public noncomputable def remark_7_5_6_addEquivProd : Example_7_5_7.E ≃+ (ZMod 2 × ZMod 2) :=
  Example_7_5_7.toProd

/-- Companion for `Remark 7.5.6` (2): `remark_7_5_6_addEquivProd` reads the class through the
`(coeff 0, coeff 1)` bit pair `Example_7_5_7.bitsFun`. -/
theorem remark_7_5_6_addEquivProd_apply (x : Example_7_5_7.E) :
    Example_7_5_7.bitsFun x = remark_7_5_6_addEquivProd x :=
  sorry

/-- Auxiliary bridge for `Remark 7.5.6` (2): under the additive equivalence
`remark_7_5_6_addEquivProd`, the named element `00` is the zero of `ZMod 2 × ZMod 2`. -/
theorem remark_7_5_6_toProd_e00 :
    remark_7_5_6_addEquivProd Example_7_5_7.e00 = 0 :=
  sorry

/- Remark 7.5.6: the reused additive owners this remark is built on. -/
#check @Example_7_5_7.toProd

end Ch7

end
