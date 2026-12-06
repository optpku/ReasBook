/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.Coset.Basic

open scoped Pointwise

/-!
# Cosets as equivalence classes: `[a]_H = aH`

Shoup, section 6.3 (Definition 6.3.2): the equivalence classes of the congruence
`a ≡ b (mod H)` on a group `G` (with subgroup `H`) are called the *cosets* of `H` in `G`; any
member of a coset is a *representative* of that coset. In the notation of Notation 6.3.2 the class
of `a` is `[a]_H`, and it is the coset `aH := {a * h : h ∈ H}`, i.e. the scalar set action
`a • (H : Set G)`.

Nothing new is introduced here: the class of `a` for the relation `QuotientGroup.leftRel H`
(equivalently the source's multiplicative congruence `a * b⁻¹ ∈ H`) is mathlib's
`QuotientGroup.eq_class_eq_leftCoset`, and the coset `aH` is the `Pointwise` scalar set action on
the subgroup `H`. These declarations only fix the source-facing vocabulary and expose it for
downstream quotient-group items.
-/

public section

universe u

namespace Ch6

/-- Definition 6.3.2 (core): the equivalence class `[a]_H` containing `a` — the class of the coset
relation `QuotientGroup.leftRel H`, i.e. of `a ≡ b (mod H)` — is exactly the coset
`aH = a • (H : Set G)`. -/
theorem cosetClass_eq_left_coset {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    {x : G | (x : G ⧸ H) = a} = a • (H : Set G) :=
  sorry

/-- Definition 6.3.2 (set-builder form): the coset `aH := {a * h : h ∈ H}` is the image of `H`
under left translation by `a`, matching the source's multiplicative presentation
`[a]_H = aH = {a h : h ∈ H}`. -/
theorem cosetClass_eq_image {G : Type u} [Group G] (H : Subgroup G) (a : G) :
    {x : G | (x : G ⧸ H) = a} = (fun h ↦ a * h) '' (H : Set G) :=
  sorry

/-- Definition 6.3.2 (representative view): a group element `b` is a representative of the coset
`aH` — i.e. `b` lies in the class `[a]_H` — exactly when `b ∈ a • (H : Set G)`. -/
theorem mem_cosetClass_iff {G : Type u} [Group G] (H : Subgroup G) (a b : G) :
    (b : G ⧸ H) = a ↔ b ∈ a • (H : Set G) :=
  sorry

end Ch6

end
