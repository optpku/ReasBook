/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Setoid.Partition

open scoped Pointwise

/-!
# Quotient and coset API for the congruence modulo `H`

Reusable bridge between the congruence setoid `Ch6.instSetoidAddCongruentMod H` of an abelian
group `G` modulo a subgroup `H`, its equivalence classes, and the cosets
`a + H = a +ᵥ (H : Set G)`. The quotient classes are the elements of
`Quotient (instSetoidAddCongruentMod H)` and are described by their defining relation; the
set-valued view of a class does not depend on the separate `Ch6.cosetSet` owner.
-/

public section

universe u

namespace Ch6

variable {G : Type u} [AddCommGroup G]

/-- The source congruence bundled as a setoid for the chosen subgroup. -/
@[expose] def instSetoidAddCongruentMod (H : AddSubgroup G) : Setoid G :=
  ⟨AddCongruentMod H, addCongruentMod_equivalence H⟩

theorem instSetoidAddCongruentMod_rel_iff (H : AddSubgroup G) (x a : G) :
    (instSetoidAddCongruentMod H) x a ↔ AddCongruentMod H x a :=
  Iff.rfl

/-- `x` lies in the congruence class `[a]_H` of `a : G` exactly when `x ≡ a (mod H)`, i.e.
`x - a ∈ H`; this is the source's `x ∈ [a]_H ↔ x ≡ a (mod H)`. -/
theorem mem_sameClass_iff (H : AddSubgroup G) (a x : G) :
    (instSetoidAddCongruentMod H) x a ↔ x - a ∈ H :=
  (instSetoidAddCongruentMod_rel_iff H x a).trans (addCongruentMod_iff H x a)

/-- The subset of `G` consisting of the members of the class `[a]_H` is the coset
`a + H = {a + h : h ∈ H}`, i.e. `[a]_H = a + H`. -/
theorem class_subset_eq_addCoset (H : AddSubgroup G) (a : G) :
    {x : G | (instSetoidAddCongruentMod H) x a} = a +ᵥ (H : Set G) :=
  sorry

/-- The class set of the congruence setoid is exactly the family of cosets `a + H`; combined with
`class_subset_eq_addCoset` this says that `G` is partitioned into cosets. -/
theorem classes_instSetoidAddCongruentMod (H : AddSubgroup G) :
    (instSetoidAddCongruentMod H).classes =
      {c : Set G | ∃ a : G, c = a +ᵥ (H : Set G)} :=
  sorry

/-- The classes of the congruence setoid form a set partition of `G`, coherent with the setoid;
this is the source's statement that the cosets partition `G`. -/
theorem isPartition_classes_instSetoidAddCongruentMod (H : AddSubgroup G) :
    Setoid.IsPartition (instSetoidAddCongruentMod H).classes :=
  sorry

end Ch6

end
