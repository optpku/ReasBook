/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_1_2_EquivalenceClass
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_1_1
public import Mathlib.Data.Setoid.Partition

/-!
# Definition 2.1.3: representatives and the partition by equivalence classes

Shoup, §2.1. After Theorem 2.1.1 each equivalence class is nonempty, each element of the carrier
belongs to a unique equivalence class, and the distinct equivalence classes form a partition of
the carrier. A member of an equivalence class is called a *representative* of the class; the
source fixes terminology only, not a choice of representative.

The carrier is the type `α`, the relation is the bundled parameter `r : Setoid α`, and the class
of `a` is `Ch2.equivalenceClassOf r a`. The partition statement is exactly mathlib's
`Setoid.isPartition_classes`, with uniqueness supplied by `Setoid.classes_eqv_classes` and
nonemptiness by `Setoid.nonempty_of_mem_partition`.
-/

public section

universe u

-- Definition 2.1.3: the classes of an equivalence relation `r` form a partition of its carrier,
-- every element lies in a unique class, each class is nonempty, and membership in the class of
-- `b` is the relation `r a b`.
#check @Setoid.classes
#check @Setoid.isPartition_classes
#check @Setoid.classes_eqv_classes
#check @Setoid.nonempty_of_mem_partition
#check @Setoid.empty_notMem_classes
#check @Setoid.rel_iff_exists_classes
#check @Ch2.equivalenceClassOf_mem_classes
#check @Ch2.mem_equivalenceClassOf

namespace Ch2

variable {α : Type u}

/-- Definition 2.1.3: for the equivalence relation `r` on `α`, a member of an equivalence class
`c` of `r` is called a representative of the class. Concretely `a` represents `c` when
`IsRepresentative r a c`, i.e. `a ∈ c`. The setoid `r` names the ambient relation; the source
fixes terminology only, so no representative is singled out. -/
def IsRepresentative (r : Setoid α) (a : α) (c : Set α) : Prop := a ∈ c

/-- Unfolding `Ch2.IsRepresentative`: `a` represents `c` exactly when `a ∈ c`. -/
theorem isRepresentative_iff (r : Setoid α) (a : α) (c : Set α) :
    IsRepresentative r a c ↔ a ∈ c :=
  Iff.rfl

/-- A representative of a class `c` lies in `c`. -/
theorem mem_of_isRepresentative {r : Setoid α} {a : α} {c : Set α}
    (h : IsRepresentative r a c) : a ∈ c :=
  sorry

/-- A representative of the equivalence class of `b` is exactly an element equivalent to `b`. -/
theorem isRepresentative_equivalenceClassOf (r : Setoid α) (a b : α) :
    IsRepresentative r a (equivalenceClassOf r b) ↔ r a b :=
  sorry

/-- A class of `r` always has the form `{x | r x b}` for some `b`, so for `c ∈ r.classes` an
element is a representative of `c` exactly when it is equivalent to such a `b`. -/
theorem isClassRepresentative_iff (r : Setoid α) (a : α) {c : Set α}
    (hc : c ∈ r.classes) :
    IsRepresentative r a c ↔ ∃ b, c = equivalenceClassOf r b ∧ r a b :=
  sorry

end Ch2
