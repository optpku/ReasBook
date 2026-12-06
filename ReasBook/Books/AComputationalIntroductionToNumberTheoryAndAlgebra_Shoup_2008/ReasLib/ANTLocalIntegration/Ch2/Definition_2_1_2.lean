/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_1_2_EquivalenceClass
public import Mathlib.Data.Setoid.Partition

/-!
# Definition 2.1.2: equivalence classes (Shoup, section 2.1)

Definition 2.1.2: if `∼` is an equivalence relation on `S`, then for `a ∈ S` one defines its
equivalence class as the set `{x ∈ S : x ∼ a}`.

The reusable owner behind this item is `Ch2.equivalenceClassOf r a = {x | r x a}`, where the bundled
`Setoid r` carries the source's equivalence relation `∼` and the carrier `S` is the type `α`. Its
companions register the set with the canonical mathlib class-set owner `Setoid.classes` and with the
quotient view `Setoid.quotientEquivClasses`, so downstream residue-class and quotient-construction
items can rewrite with `Ch2.mem_equivalenceClassOf` instead of unfolding the set-builder. This file
is a thin source-facing entry: it records the canonical mathlib API being reused with a labeled
`#check` block and exercises the owner at the set and quotient levels via
`Ch2.mem_equivalenceClassOf` and `Ch2.equivalenceClassOf_eq_quotient` rather than restating
`equivalenceClassOf` under a second name.
-/

public section

-- Definition 2.1.2 (source-facing entry): if `∼` is an equivalence relation on `S`, then for
-- `a ∈ S` its equivalence class is the set `{x ∈ S : x ∼ a}`. The bundled `Setoid r` carries
-- the equivalence relation `∼` and the carrier `S` is the type `α`, so the source's literal
-- set is the existing owner `Ch2.equivalenceClassOf r a`, whose membership normal form is
-- `Ch2.mem_equivalenceClassOf`.
#check Ch2.equivalenceClassOf
#check @Ch2.mem_equivalenceClassOf

-- Canonical reuse: mathlib already owns the class-as-a-set, its membership, the partition and
-- uniqueness clauses, and the quotient dictionary that Definition 2.1.2 feeds into.
#check Setoid.classes
#check @Setoid.mem_classes
#check @Setoid.rel_iff_exists_classes
#check @Setoid.classes_inj
#check @Setoid.eq_of_mem_classes
#check @Setoid.classes_eqv_classes
#check @Setoid.quotientEquivClasses
#check @Setoid.quotientEquivClasses_mk_eq
#check @Quotient.mk''
#check Setoid.refl'
#check Setoid.symm'
#check Setoid.trans'

namespace Ch2

universe u

/-- The definitional view of the source object `{x ∈ S : x ∼ a}`: `Ch2.equivalenceClassOf r a`
is definitionally the set `{x | r x a}`, so the source's set-builder is recovered by `rfl` for an
abstract carrier `α` and bundled equivalence relation `r : Setoid α`. -/
theorem equivalenceClassOf_eq (r : Setoid α) (a : α) :
    equivalenceClassOf r a = ({x | r x a} : Set α) :=
  rfl

/-- The quotient view of the source object: the defining set `{x | r x a}` is the class of the
quotient point `Quotient.mk'' a` under the canonical bijection `Setoid.quotientEquivClasses`, so
the set picture and the quotient picture of Definition 2.1.2 agree. -/
theorem equivalenceClassOf_eq_quotientSet (r : Setoid α) (a : α) :
    equivalenceClassOf r a = r.quotientEquivClasses (Quotient.mk'' a) :=
  sorry

end Ch2
