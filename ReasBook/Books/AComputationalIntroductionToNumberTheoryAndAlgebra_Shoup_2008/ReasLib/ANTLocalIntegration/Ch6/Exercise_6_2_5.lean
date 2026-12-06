/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_5_6_Multiples
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Set.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Exercise 6.2.5: the multiple sets of a product of abelian groups

Shoup, Exercise 6.12 (labelled Exercise 6.2.5 here), §6.2 *Subgroups*. For abelian groups `G₁`, `G₂`
and an integer `m`, the source defines `mG := {m·a : a ∈ G}` and asserts the set equality
`m(G₁ × G₂) = mG₁ × mG₂`.

The product `G₁ × G₂` is written additively with coordinatewise integer scalar action, so the
pointwise law is mathlib's `Prod.smul_mk`: `m • (a, b) = (m • a, m • b)`. The labeled entries below
recover the source's set-level conclusion, expressed through the canonical scalar-multiple owner
`Ch6.scalarMultipleRange` (the range of `zsmulAddGroupHom m`), both for general sets `S`, `T` of
scalars and in the exact source form for whole groups.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.2.5: coordinatewise scalar multiples of a product set are exactly the product of the
coordinatewise scalar multiple sets, for an integer `m` and subsets `S`, `T` of abelian groups.
This is the set-level form of `Prod.smul_mk`. -/
theorem exercise_6_2_5_zsmul_prod {G₁ : Type u} {G₂ : Type u} [AddCommGroup G₁]
    [AddCommGroup G₂] (m : ℤ) (S : Set G₁) (T : Set G₂) :
    (fun x : G₁ × G₂ ↦ m • x) '' (S ×ˢ T) =
      ((fun a : G₁ ↦ m • a) '' S) ×ˢ ((fun b : G₂ ↦ m • b) '' T) :=
  sorry

/-- Exercise 6.2.5: for abelian groups `G₁`, `G₂` and an integer `m`, the set of `m`-multiples in
`G₁ × G₂` is exactly `mG₁ × mG₂`, i.e. the product of the scalar-multiple subgroups
`Ch6.scalarMultipleRange G₁ m` and `Ch6.scalarMultipleRange G₂ m`. -/
theorem exercise_6_2_5 {G₁ : Type u} {G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    (m : ℤ) :
    (fun x : G₁ × G₂ ↦ m • x) '' (Set.univ : Set (G₁ × G₂)) =
      (scalarMultipleRange G₁ m : Set G₁) ×ˢ (scalarMultipleRange G₂ m : Set G₂) :=
  sorry

/-- Exercise 6.2.5 (product subgroup form): the set of `m`-multiples of the product group
`G₁ × G₂`, bundled by `Ch6.scalarMultipleRange`, is the product subgroup
`(mG₁).prod (mG₂)` with underlying set `mG₁ × mG₂`. -/
theorem exercise_6_2_5_prod {G₁ : Type u} {G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
    (m : ℤ) :
    ((scalarMultipleRange (G₁ × G₂) m : Set (G₁ × G₂)) =
      ((scalarMultipleRange G₁ m).prod (scalarMultipleRange G₂ m) : Set (G₁ × G₂))) :=
  sorry

end Ch6

end
