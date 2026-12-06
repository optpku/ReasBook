/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Setoid.Partition

/-!
# Equivalence classes of a `Setoid` (Shoup, Definition 2.1.2)

Reusable primitive owner behind Definition 2.1.2 of Shoup's *A Computational Introduction to
Number Theory and Algebra*, section 2.1. If `∼` is an equivalence relation on a set `S` and
`a ∈ S`, its equivalence class is the set `{x ∈ S : x ∼ a}`.

The bundled core owner `Setoid α` supplies the relation together with its `Equivalence` witness,
so the source hypothesis "`∼` is an equivalence relation" is carried by the explicit parameter
`r : Setoid α` and the carrier `S` is the type `α`. `Ch2.equivalenceClassOf r a` is the source's
literal set, and mathlib's canonical owner of the *collection* of classes is `Setoid.classes`; the
companions below register the two views with each other and record the quotient dictionary.
-/

public section

namespace Ch2

universe u

variable {α : Type u}

/-- Definition 2.1.2: if `∼` is an equivalence relation on `S`, then for `a ∈ S` its equivalence
class is the set `{x ∈ S : x ∼ a}`. For the bundled `Setoid r` whose relation `r.r` is the
source's `∼`, that set is `{x | r x a}`, returned here as the observable data
`Ch2.equivalenceClassOf r a : Set α`. -/
@[expose] def equivalenceClassOf (r : Setoid α) (a : α) : Set α :=
  {x | r x a}

/-- Membership normal form for `Ch2.equivalenceClassOf`: `x` lies in the equivalence class of `a`
exactly when `x ∼ a`. This sends the source's set-builder into the `Iff` API used downstream. -/
theorem mem_equivalenceClassOf (r : Setoid α) (x a : α) :
    x ∈ equivalenceClassOf r a ↔ r x a :=
  Iff.rfl

/-- The equivalence class of `a` is an element of mathlib's canonical class set `Setoid.classes`,
the set of all `{x | r x y}`. -/
theorem equivalenceClassOf_mem_classes (r : Setoid α) (a : α) :
    equivalenceClassOf r a ∈ r.classes :=
  sorry

/-- Class-membership dictionary: `x` lies in the equivalence class of `a` exactly when `x` and `a`
both belong to a common class of `r`. This is the transport lemma into `Setoid.classes`. -/
theorem mem_equivalenceClassOf_iff_exists_classes (r : Setoid α) (x a : α) :
    x ∈ equivalenceClassOf r a ↔ ∃ c ∈ r.classes, x ∈ c ∧ a ∈ c :=
  sorry

/-- Quotient view of the equivalence class: the set `{x | r x a}` is the class of the quotient
point `Quotient.mk'' a` under the canonical bijection `Setoid.quotientEquivClasses`, so the set
picture and the quotient picture of Definition 2.1.2 agree. -/
theorem equivalenceClassOf_eq_quotient (r : Setoid α) (a : α) :
    equivalenceClassOf r a = r.quotientEquivClasses (Quotient.mk'' a) :=
  sorry

end Ch2
