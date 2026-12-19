/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.AdjointGradient

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

/- Definition 6.40 lies in the chapter's adjoint-gradient / feasible argmax-selection domain.

Sampled owner-style declarations:
- mathlib `gradient`, the canonical ambient owner for the quadratic model's first-order term;
- mathlib `IsMaxOn`, the canonical feasible-set owner for pointwise maximizers;
- Chapter 6 `smoothedPrimalObjectiveArgmax` in `Definition_6_30`, the nearby project pattern for
  encoding a selected feasible maximizer by an argmax-set owner rather than by a second wrapper
  structure.

Best owner abstraction:
- source-facing: a feasible-set endomorphism `V : Q₂ → Q₂` selecting, for each feasible base
  point `u`, a maximizer of the displayed quadratic model on `Q₂`;
- core/canonical: `adjointGradientArgmax Q₂ φ Lphi u`, built from `IsMaxOn`;
- bridge/view: `IsAdjointGradientMappingOn Q₂ φ Lphi V`, the pointwise membership condition in
  that canonical argmax owner.

Primitive data:
- the feasible set `Q₂`;
- the scalar field `φ : E₂ → ℝ`;
- the curvature parameter `Lphi`;
- the feasible-set endomorphism `V : Q₂ → Q₂`.

Derived API:
- the pointwise quadratic maximand `adjointGradientMaximand φ Lphi u`;
- its feasible argmax set `adjointGradientArgmax Q₂ φ Lphi u`;
- the adjoint-gradient mapping predicate `IsAdjointGradientMappingOn Q₂ φ Lphi V`.

Source/core/bridge triage:
- source-facing: Definition 6.40's adjoint gradient mapping `V`;
- core/canonical: `adjointGradientArgmax`;
- bridge/view: `IsAdjointGradientMappingOn`.

This item is not a pure recall in the current project, because the expected owner did not yet
exist. The repair therefore introduces the minimal source-facing owner layer directly, using the
canonical feasible-maximizer predicate `IsMaxOn` and the same argmax-set design already used in
Chapter 6 for selected maximizers.
-/

section

variable {E₂ : Type u}
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

#check (_root_.adjointGradientMaximand : (E₂ → ℝ) → ℝ → E₂ → E₂ → ℝ)

#check (_root_.adjointGradientArgmax : Set E₂ → (E₂ → ℝ) → ℝ → E₂ → Set E₂)

#check (_root_.mem_adjointGradientArgmax_iff :
  ∀ (Q₂ : Set E₂) (φ : E₂ → ℝ) (Lphi : ℝ) (u v : E₂),
    v ∈ adjointGradientArgmax Q₂ φ Lphi u ↔
      v ∈ Q₂ ∧ IsMaxOn (adjointGradientMaximand φ Lphi u) Q₂ v)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_40.lean
Definition 6.40 [Chapter6_1.json:93]: an adjoint gradient mapping on `Q₂` is a feasible-set
endomorphism `V : Q₂ → Q₂` such that for every `u ∈ Q₂`, the point `V(u)` belongs to the
feasible argmax set of
`v ↦ ⟪∇φ(u), v - u⟫ - (L₂(φ) / 2) ‖v - u‖²` on `Q₂`.
-/
#check (_root_.IsAdjointGradientMappingOn :
  ∀ (Q₂ : Set E₂), (E₂ → ℝ) → ℝ → (Q₂ → Q₂) → Prop)

#check (_root_.isAdjointGradientMappingOn_iff :
  ∀ (Q₂ : Set E₂) (φ : E₂ → ℝ) (Lphi : ℝ) (V : Q₂ → Q₂),
    IsAdjointGradientMappingOn Q₂ φ Lphi V ↔
      ∀ u : Q₂, IsMaxOn (adjointGradientMaximand φ Lphi (u : E₂)) Q₂ (V u : E₂))

#check (_root_.isAdjointGradientMappingOn_isMaxOn :
  ∀ {Q₂ : Set E₂} {φ : E₂ → ℝ} {Lphi : ℝ} {V : Q₂ → Q₂},
    IsAdjointGradientMappingOn Q₂ φ Lphi V → ∀ u : Q₂,
      IsMaxOn (adjointGradientMaximand φ Lphi (u : E₂)) Q₂ (V u : E₂))

end
