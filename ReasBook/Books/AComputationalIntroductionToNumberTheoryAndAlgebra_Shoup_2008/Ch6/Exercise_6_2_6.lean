/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.ProdProjection

/-!
# Exercise 6.2.6: the first projection image `H₁` of a subgroup of `G₁ × G₂`

Shoup, Exercise 6.13 (labelled Exercise 6.2.6 here): for abelian groups `G₁`, `G₂` and a subgroup
`H` of `G₁ × G₂`, the set

  `H₁ := {a₁ ∈ G₁ : (a₁, a₂) ∈ H for some a₂ ∈ G₂}`

is a subgroup of `G₁`.

Translation: the source's `H₁` is the bundled subgroup `AddSubgroup.prodFstImage H` of
`ReasLib.Algebra.Subgroup.ProdProjection`, the image of `H` under the first projection
`AddMonoidHom.fst G₁ G₂`. This file keeps the labeled source-facing entry as a thin membership
bridge between the source set-builder description and that canonical owner. The generalization to
`AddGroup` (dropping commutativity) is evidence-backed: `AddSubgroup.map` and `AddMonoidHom.fst`
require only `AddGroup`.
-/

public section

universe u v

namespace Ch6

/-- Exercise 6.2.6: for abelian groups `G₁`, `G₂` and a subgroup `H` of `G₁ × G₂`, the source's set
`H₁ := {a₁ ∈ G₁ : (a₁, a₂) ∈ H for some a₂ ∈ G₂}` is the carrier of the projection-image subgroup
`AddSubgroup.prodFstImage H : AddSubgroup G₁`, so it is a subgroup of `G₁`.
The bridge records the source set-builder membership `a₁ ∈ H₁` as the existence of a second
coordinate `a₂` with `(a₁, a₂) ∈ H`. -/
theorem exercise_6_2_6 {G₁ : Type u} {G₂ : Type v} [AddGroup G₁] [AddGroup G₂]
    (H : AddSubgroup (G₁ × G₂)) (a₁ : G₁) :
    a₁ ∈ AddSubgroup.prodFstImage H ↔ ∃ a₂ : G₂, (a₁, a₂) ∈ H :=
  AddSubgroup.prodFstImage_mem_iff H a₁

end Ch6

end
