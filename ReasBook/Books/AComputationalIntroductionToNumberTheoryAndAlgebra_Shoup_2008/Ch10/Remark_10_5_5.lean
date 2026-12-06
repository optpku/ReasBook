/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_5_5_GenericAmbient
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Remark 10.5.5: the algorithms generalize to any finite cyclic group

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 345.




The generic ambient hypothesis is the reusable class `DiscreteLog.GenericDiscreteLogAmbient`,
owned by the sibling module `Ch10.Remark_10_5_5_GenericAmbient`. This file keeps the labeled
source-facing entry: the concrete group `Z_p^* = (ZMod p)ˣ` of the chapter satisfies that generic
hypothesis (`zmodUnits_genericAmbient`, with its operation companions), and the check anchors list
the generic owners that replace `Z_p^*`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/-- Remark 10.5.5: for a prime `p`, the chapter's group `Z_p^* = (ZMod p)ˣ` is an instance of the
generic ambient hypothesis of the remark: it is finite and cyclic, its elements are enumerated by
`Fintype` with decidable equality, and its group operation is the observable multiplication with
`op a b = a * b`. Any algorithm stated over `[DiscreteLog.GenericDiscreteLogAmbient G]` therefore
applies to `Z_p^*`. -/
@[implicit_reducible]
noncomputable def zmodUnits_genericAmbient (p : ℕ) (hp : p.Prime) :
    DiscreteLog.GenericDiscreteLogAmbient (ZMod p)ˣ where
  finite_cyclic := @DiscreteLog.instIsCyclicAmbientOfIsCyclic _
    (inferInstance) (inferInstance) (ZMod.isCyclic_units_prime hp)
  fintype := Fintype.ofFinite _
  decEq := inferInstance
  op := (· * ·)
  op_spec := fun _ _ ↦ rfl

/-- Specification of the operation field in the source's `Z_p^*` example: the observable group
operation of `Ch10.zmodUnits_genericAmbient p hp` is multiplication. -/
theorem zmodUnits_genericAmbient_op_spec (p : ℕ) (hp : p.Prime)
    (a b : (ZMod p)ˣ) :
    (Ch10.zmodUnits_genericAmbient p hp).op a b = a * b :=
  sorry

end Ch10

/-! Generic owners replacing `Z_p^*`, and the `Z_p^*` cyclicity anchor. -/
#check @DiscreteLog.GenericDiscreteLogAmbient
#check @DiscreteLog.GenericDiscreteLogAmbient.op_spec
#check @DiscreteLog.GenericDiscreteLogAmbient.ofOp
#check @DiscreteLog.GenericDiscreteLogAmbient.toIsCyclicAmbient
#check @DiscreteLog.IsCyclicAmbient
#check @ZMod.isCyclic_units_prime
