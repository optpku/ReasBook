/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The `m`-multiplication map of an abelian group

For an additive commutative group `G` and an integer `m`, the `m`-multiplication map is the
endomorphism `a ↦ m • a`. Its image is the subgroup `mG` of `m`-multiples and its kernel is the
subgroup `G{m}` of elements annihilated by `m`. When `G` is written multiplicatively, the
corresponding `m`-power map sends `a` to `a ^ m` and its image is `G ^ m`.
-/

@[expose] public section

universe u

namespace ReasLib

variable (G : Type u) [AddCommGroup G]

/-- The `m`-multiplication map of an additive commutative group `G`: the endomorphism of `G`
sending `a` to `m • a`. -/
noncomputable def multiplicationHom (m : ℤ) : G →+ G :=
  zsmulAddGroupHom m

/-- The `m`-multiplication map sends `a` to `m • a`. -/
theorem multiplicationHom_apply (m : ℤ) (a : G) : multiplicationHom G m a = m • a :=
  sorry

/-- The image of the `m`-multiplication map is the subgroup `mG` of the elements `m • a`, and
this is the range of the endomorphism. -/
theorem multiplicationHom_image (m : ℤ) (x : G) :
    x ∈ (multiplicationHom G m).range ↔ ∃ a : G, m • a = x :=
  sorry

/-- The kernel of the `m`-multiplication map is the subgroup `G{m}` of the elements `x` with
`m • x = 0`. -/
theorem multiplicationHom_ker (m : ℤ) (x : G) :
    x ∈ (multiplicationHom G m).ker ↔ m • x = 0 :=
  sorry

variable {G}

/-- The `m`-power map of a written multiplicatively commutative group `G`: the endomorphism of
`G` sending `a` to `a ^ m`. -/
noncomputable def powerHom {G : Type u} [CommGroup G] (m : ℤ) : G →* G :=
  zpowGroupHom m

/-- The image of the `m`-power map is the subgroup `G ^ m` of the elements `a ^ m`. -/
theorem powerHom_image {G : Type u} [CommGroup G] (m : ℤ) (x : G) :
    x ∈ (powerHom m).range ↔ ∃ a : G, a ^ m = x :=
  sorry

/-- The kernel of the `m`-power map is the subgroup of the elements `x` with `x ^ m = 1`. -/
theorem powerHom_ker {G : Type u} [CommGroup G] (m : ℤ) (x : G) :
    x ∈ (powerHom m).ker ↔ x ^ m = 1 :=
  sorry

end ReasLib
