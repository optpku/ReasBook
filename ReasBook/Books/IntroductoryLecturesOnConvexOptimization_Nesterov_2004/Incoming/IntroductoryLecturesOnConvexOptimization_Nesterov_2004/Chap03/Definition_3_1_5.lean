/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.Subdifferential.WithTop
import ReasLib.Analysis.Convex.Subdifferential.WithTopAffine

open scoped WithTopConvexAnalysis

universe u v

export WithTopConvexAnalysis (subdifferential)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_5.lean
Definition 3.1.5. The textbook states the subgradient condition on `ℝⁿ`. It applies to any real
inner-product space over a seminormed additive group. The effective domain `dom f` consists of
points where the value of `f` is finite. A subgradient at such a point defines an affine lower
support on that domain. The unconstrained subdifferential collects all these subgradients. -/
#check (@_root_.IsSubgradientAt :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → V → V → Prop)

#check (@_root_.IsSubgradientAt.mem_dom :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {x0 g : V},
    IsSubgradientAt f x0 g → x0 ∈ dom f)

#check (@_root_.IsSubgradientAt.comp_affineMap :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : W → WithTop ℝ} {g : V →ᵃ[ℝ] W} {x0 : V} {h : W},
    IsSubgradientAt f (g x0) h → IsSubgradientAt (f ∘ g) x0 (g.linear.adjoint h))

#check (@_root_.WithTopConvexAnalysis.subdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → V → Set V)

#check (@_root_.mem_subdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {x0 g : V},
    g ∈ ∂ f(x0) ↔ IsSubgradientAt f x0 g)

#check (@_root_.IsSubgradientAt.coe_real_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {x0 g : V},
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x0 g ↔
      ∀ y : V, f y ≥ f x0 + inner ℝ g (y - x0))

#check (@_root_.mem_subdifferential_coe_real_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {x0 g : V},
    g ∈ ∂ (fun y ↦ (f y : WithTop ℝ))(x0) ↔
      ∀ y : V, f y ≥ f x0 + inner ℝ g (y - x0))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_5_1.lean
Definition 3.1.5.1: the constrained subdifferential of an extended-real-valued function `f`
at a point `x₀` relative to a set `Q` is the canonical set `constrainedSubdifferential Q f x₀`,
written `∂[Q] f(x₀)`, consisting of all vectors whose affine support inequality holds for every
`y ∈ Q`, with `x₀` itself lying in `Q ∩ dom f`. -/
#check (@_root_.constrainedSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    Set V → (V → WithTop ℝ) → V → Set V)

/- Membership in the constrained subdifferential unfolds to the feasibility condition
`x₀ ∈ Q ∩ dom f` together with the affine lower-support inequality on `Q`. -/
#check (@_root_.mem_constrainedSubdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Set V} {f : V → WithTop ℝ} {x0 g : V},
    g ∈ ∂[Q] f(x0) ↔
      x0 ∈ Q ∧
        x0 ∈ dom f ∧
        ∀ ⦃y : V⦄, y ∈ Q →
          f y ≥ f x0 + (inner ℝ g (y - x0) : WithTop ℝ))
