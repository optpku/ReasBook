/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_7_3_CyclicAmbient

/-!
# The generic ambient hypothesis of Remark 10.5.5

Source (Shoup, §11.0 / book §10, Remark 10.5.5): although the algorithms of the chapter are
stated for `Z_p^*`, they "trivially generalize to any finite cyclic group that has a suitably
compact representation of group elements and an efficient algorithm for performing the group
operation on these representations."

This module owns the reusable primitive `DiscreteLog.GenericDiscreteLogAmbient G`, a data-carrying
class over a fixed carrier `G` with `[Group G]`. It records, in the source's own terms:

- the finite-cyclic ambient hypothesis, as the parent `DiscreteLog.IsCyclicAmbient G`
  (from `Ch11.Remark_11_7_3_CyclicAmbient`);
- element tractability: the concrete finite enumeration `Fintype G` and decidable equality
  `DecidableEq G`, the Lean proxy for a "compact representation of group elements";
- the observable group operation `op : G → G → G` together with the law `op_spec` that it computes
  multiplication. The word "efficient" has no machine model in the source, so no running-time
  datum is invented; `op` is a decidable function that downstream generic algorithms may call.

Contracts come from the Chapter 11 companion `IsCyclicAmbient`, which owns finiteness and
cyclicity; this class does not duplicate them. Instances for concrete groups are built with
`GenericDiscreteLogAmbient.ofOp`; the chapter algorithms then take
`[DiscreteLog.GenericDiscreteLogAmbient G]` as an ambient hypothesis.
-/

@[expose] public section

namespace DiscreteLog

/-- The generic ambient hypothesis of Remark 10.5.5: a finite cyclic group `G` with an observable,
compact element representation (`Fintype`, `DecidableEq`) and an observable group operation `op`
computing multiplication. The parent `finite_cyclic` records the source's "finite cyclic group";
`op_spec` records that `op` performs the group operation on the chosen representations. -/
class GenericDiscreteLogAmbient (G : Type u) [Group G] : Type u where
  /-- The source's finite cyclic group hypothesis. -/
  finite_cyclic : DiscreteLog.IsCyclicAmbient G
  /-- A finite enumeration of the group elements: the compact representation datum. -/
  fintype : Fintype G
  /-- Decidable equality of group elements, so the representation is testable for equality. -/
  decEq : DecidableEq G
  /-- The observable algorithm for the group operation on the chosen representations. -/
  op : G → G → G
  /-- The observable operation `op` computes the group multiplication. -/
  op_spec : ∀ a b : G, op a b = a * b

/-- Constructor for `GenericDiscreteLogAmbient` from a finite cyclic group and an explicit
observable operation `op` with its law. The finiteness and cyclicity are supplied as
`[Finite G] [IsCyclic G]`; element tractability as `[Fintype G] [DecidableEq G]`. -/
@[implicit_reducible]
def GenericDiscreteLogAmbient.ofOp (G : Type u) [Group G] [Finite G] [IsCyclic G] [Fintype G]
    [DecidableEq G] (op : G → G → G) (hop : ∀ a b : G, op a b = a * b) :
    GenericDiscreteLogAmbient G where
  finite_cyclic := inferInstance
  fintype := inferInstance
  decEq := inferInstance
  op := op
  op_spec := hop

/-- The generic ambient hypothesis supplies the finite-cyclic ambient class as an instance, so
downstream statements may use `[IsCyclicAmbient G]` facts inferred from
`[GenericDiscreteLogAmbient G]`. -/
instance GenericDiscreteLogAmbient.toIsCyclicAmbient (G : Type u) [Group G]
    [GenericDiscreteLogAmbient G] : DiscreteLog.IsCyclicAmbient G :=
  GenericDiscreteLogAmbient.finite_cyclic

/-- Source-companion bundle for `GenericDiscreteLogAmbient`: a `Prop`-valued characterization of
the ambient hypothesis, for use where only the existence of the source data matters. It says `G` is
finite cyclic, has a finite element enumeration and decidable equality, and has an observable
operation computing multiplication. Downstream code that needs the actual data uses the class
fields (`GenericDiscreteLogAmbient.op`, `.op_spec`, `.fintype`, `.decEq`, `.finite_cyclic`);
this bundle never replaces that data by a witness. -/
theorem GenericDiscreteLogAmbient.spec (G : Type u) [Group G] :
    Nonempty (GenericDiscreteLogAmbient G) ↔
      (DiscreteLog.IsCyclicAmbient G ∧ Nonempty (Fintype G) ∧
        Nonempty (DecidableEq G) ∧ ∃ op : G → G → G, ∀ a b : G, op a b = a * b) :=
  sorry

/-- The canonical instance: any finite cyclic group with a finite element enumeration and decidable
equality is a generic ambient group, using the group multiplication itself as the observable
operation. Alternative observable implementations are built with
`GenericDiscreteLogAmbient.ofOp`. -/
instance instGenericDiscreteLogAmbientOfFiniteIsCyclic (G : Type u) [Group G] [Finite G]
    [IsCyclic G] [Fintype G] [DecidableEq G] : GenericDiscreteLogAmbient G :=
  GenericDiscreteLogAmbient.ofOp G (fun a b ↦ a * b) (fun _ _ ↦ rfl)

end DiscreteLog
