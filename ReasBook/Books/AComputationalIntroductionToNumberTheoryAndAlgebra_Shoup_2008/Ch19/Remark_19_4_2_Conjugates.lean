/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Function.Iterate

/-!
# Conjugates as iterates of a self-map

For a self-map `σ : E → E`, `IsConjugate σ β α` means that `β` is an iterate
`σ^[n] α` of `α`. When every point is periodic under `σ` (as for the Frobenius automorphism of a finite field), this relation is an equivalence relation, and its
classes are the conjugacy classes of the source.
-/

public section

universe u

namespace Ch19.Remark_19_4_2

/-- `β` is conjugate to `α` under `σ` when `β` is an iterate `σ^[n] α` of `α`. -/
def IsConjugate {E : Type u} (σ : E → E) (β α : E) : Prop :=
  ∃ n : ℕ, β = σ^[n] α

/-- Unfolding `IsConjugate`: the conjugates of `α` are the forward iterates of `α`. -/
theorem isConjugate_iff_exists_iterate {E : Type u} (σ : E → E) (β α : E) :
    IsConjugate σ β α ↔ ∃ n : ℕ, β = σ^[n] α := Iff.rfl

/-- Every element is conjugate to itself. -/
theorem isConjugate_refl {E : Type u} (σ : E → E) (α : E) : IsConjugate σ α α := sorry

/-- The conjugate-to relation is transitive. -/
theorem isConjugate_trans {E : Type u} (σ : E → E) {α β γ : E}
    (hγβ : IsConjugate σ γ β) (hβα : IsConjugate σ β α) : IsConjugate σ γ α := sorry

/-- For a periodic action, one can return to the starting point by forward iteration. -/
theorem isConjugate_symm {E : Type u} {σ : E → E} (hσ : ∀ x : E, ∃ n : ℕ, 0 < n ∧ σ^[n] x = x)
    {α β : E} (h : IsConjugate σ β α) : IsConjugate σ α β := sorry

/-- When every point of `σ` is periodic, conjugacy over `σ` is an equivalence relation. -/
theorem isConjugate_equivalence {E : Type u} {σ : E → E} (hσ : ∀ x : E, ∃ n : ℕ, 0 < n ∧ σ^[n] x = x) :
    Equivalence (IsConjugate σ) := sorry

/-- The conjugacy setoid of a self-map with every point periodic `σ`: two elements are related when
one is an iterate of the other. -/
def conjugacySetoid {E : Type u} (σ : E → E) (hσ : ∀ x : E, ∃ n : ℕ, 0 < n ∧ σ^[n] x = x) : Setoid E :=
  ⟨IsConjugate σ, isConjugate_refl σ, fun h ↦ isConjugate_symm hσ h, isConjugate_trans σ⟩

/-- The relation of `conjugacySetoid σ hσ` is `IsConjugate σ`. -/
theorem conjugacySetoid_rel {E : Type u} (σ : E → E) (hσ : ∀ x : E, ∃ n : ℕ, 0 < n ∧ σ^[n] x = x)
    (β α : E) : (conjugacySetoid σ hσ).r β α ↔ IsConjugate σ β α := sorry

/-- The conjugacy class containing `α`: the set of elements conjugate to `α`. -/
def conjugacyClass {E : Type u} (σ : E → E) (α : E) : Set E :=
  {β | IsConjugate σ β α}

/-- Membership in `conjugacyClass σ α` is conjugacy to `α`, i.e. the elements of the
class of `α` are exactly the conjugates of `α`. -/
theorem mem_conjugacyClass_iff {E : Type u} (σ : E → E) (β α : E) :
    β ∈ conjugacyClass σ α ↔ IsConjugate σ β α := Iff.rfl

end Ch19.Remark_19_4_2
