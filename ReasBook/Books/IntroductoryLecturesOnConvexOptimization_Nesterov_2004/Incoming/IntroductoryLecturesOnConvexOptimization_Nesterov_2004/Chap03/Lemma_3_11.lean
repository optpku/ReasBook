/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5

open scoped WithTopConvexAnalysis

universe u v

/- Lemma 3.11 lies in the chapter's extended-valued convex-analysis / affine subdifferential
calculus on Euclidean spaces.

Sampled owner declarations:
- mathlib `ConvexOn.comp_affineMap`
- `ClosedConvexOn.comp_affineMap`
- `IsSubgradientAt.comp_affineMap`
- `subdifferential`
- `mem_subdifferential_iff`

Best owner abstractions:
- `ClosedConvexOn` for the closed-convex affine-pullback statement
- `IsSubgradientAt` and `subdifferential` from `Definition_3_1_5` for the affine subgradient
  calculus statement

Primitive data:
- the affine map `g : Eₙ →ᵃ[ℝ] Eₘ`
- the ambient closed-convex hypothesis `ClosedConvexOn S φ`
- the owner-level subgradient predicate `IsSubgradientAt f (g x) h`

Derived API:
- the closed-convex pullback theorem `ClosedConvexOn.comp_affineMap`
- the set-level pullback theorem `WithTopConvexAnalysis.subdifferential_comp_affineMap_subset`

Source/core/bridge triage:
- source-facing: Lemma 3.11's two affine-pullback consequences, namely closed convexity on
  `g ⁻¹' S` and the adjoint-image inclusion for the subdifferential
- core/canonical: `ClosedConvexOn`, `IsSubgradientAt`, and `subdifferential`
- bridge/view: `ConvexOn.comp_affineMap`, which underlies the closed-convex owner theorem, and
  the finite-dimensional set-level subdifferential inclusion derived from
  `IsSubgradientAt.comp_affineMap`

The first check records closed convexity on the affine preimage. The second records the
set-level inclusion obtained from the pointwise pullback of subgradients. -/

#check (@_root_.ClosedConvexOn.comp_affineMap :
  ∀ {m n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → WithTop ℝ},
    ClosedConvexOn S φ →
    ∀ (g : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)),
      ClosedConvexOn (g ⁻¹' S) (φ ∘ g))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_11.lean
Lemma 3.11, subdifferential part: the adjoint of the linear part of `g` sends every
subgradient of `f` at `g x` to a subgradient of `f ∘ g` at `x`. In Euclidean
coordinates, when `g y = A y + b`, the pullback is under `Aᵀ`.

Membership is converted to `IsSubgradientAt` using `mem_subdifferential_iff`.
The pointwise pullback `IsSubgradientAt.comp_affineMap` gives the subgradient
at `x`, and the same membership equivalence gives the set-level inclusion. -/
#check (@_root_.WithTopConvexAnalysis.subdifferential_comp_affineMap_subset :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : F → WithTop ℝ} {g : E →ᵃ[ℝ] F} {x : E},
    g.linear.adjoint '' (∂ f((g x))) ⊆ ∂ (f ∘ g)(x))
