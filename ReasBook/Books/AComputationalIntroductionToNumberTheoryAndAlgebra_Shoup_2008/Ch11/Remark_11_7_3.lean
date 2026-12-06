/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_7_3_CyclicAmbient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_4_1_LocalResidues
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Remark 11.7.3 (§11.4 Notes)

Source (Shoup, §11.4 Notes, Remark 11.7.3): all of the algorithms presented in Chapter 11 are
completely "generic", in the sense that they work in any finite cyclic group — no property of
`Z_p^*` other than the fact that it is a cyclic group is exploited. As far as such "generic"
algorithms go, the algorithms presented for discrete logarithms are optimal [71, 98]. However,
there are faster, "nongeneric" algorithms (though still not polynomial time) for discrete
logarithms in `Z_p^*`; one such algorithm is examined in Chapter 15.

This item asserts no theorem and defines no new object: it is methodological context. In
particular, this file has **no cost model, no generic-algorithm interface, and no lower-bound or
running-time owner**, and it makes **no assertion** about optimality of generic algorithms or
about the existence, existence of nongeneric algorithms, or their complexity; the citation
[71, 98] and the Chapter 15 forward reference are literature context only.

The only reusable formal trace of the source's "finite cyclic group" hypothesis is the
`Prop`-valued class `DiscreteLog.IsCyclicAmbient G` (finite and cyclic) owned by the sibling
foundation module `Ch11.Remark_11_7_3_CyclicAmbient`, its canonical instance, its subgroup
closure, and the mathlib specializations for `Z_p^* = (ZMod p)ˣ`. These are reused below by
`#check`; the concrete generic-step anchor `DiscreteLog.cofactorPow_pow_mem` from
`Ch11.Exercise_11_4_1_LocalResidues` is included since it is the local-residue step stated in the
generic ambient form. The inference path `IsCyclicAmbient (ZMod p)ˣ` from mathlib's
`Finite`/`IsCyclic` instances is certified by the with-inference checks at the end of the file.
-/

@[expose] public section

namespace DiscreteLog

/- Remark 11.7.3: canonical-reuse anchors for the ambient hypothesis and its companions. The
checks are qualified, so they resolve regardless of whether the enclosing namespace instances are
in scope. -/
#check @DiscreteLog.IsCyclicAmbient
#check @DiscreteLog.IsCyclicAmbient.spec
#check @DiscreteLog.instIsCyclicAmbientOfIsCyclic
#check @DiscreteLog.subgroup_isCyclicAmbient
#check @DiscreteLog.IsCyclicAmbient.orderOf_eq_card_of_zpowers_eq_top
#check @DiscreteLog.cofactorPow_pow_mem
#check @IsCyclic
#check @ZMod.isCyclic_units_prime

end DiscreteLog

/- Remark 11.7.3: with-inference evidence that the ambient hypothesis is recovered from the
standard `Finite`/`IsCyclic` facts by instance search, not only by naming an instance. Mathlib
supplies `ZMod.isCyclic_units_prime` as a theorem rather than an instance, so the concrete `Z_p^*`
carrier is reached through `instIsCyclicAmbientOfIsCyclic` as anchored above. -/
example (G : Type) [Group G] [Finite G] [IsCyclic G] : DiscreteLog.IsCyclicAmbient G :=
  inferInstance

example : DiscreteLog.IsCyclicAmbient (ZMod 7)ˣ :=
  have _ : IsCyclic (ZMod 7)ˣ := ZMod.isCyclic_units_prime (by decide)
  DiscreteLog.instIsCyclicAmbientOfIsCyclic (ZMod 7)ˣ
