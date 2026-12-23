/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5

open scoped WithTopConvexAnalysis

universe u

/- The textbook states these notions on `ℝⁿ`. The ReasLib subgradient and subdifferential
definitions apply to any real inner-product space `V` over a seminormed additive commutative
group. They take an extended-real-valued function `f : V → WithTop ℝ`, a base point `x0`,
and, for the subgradient predicate, a candidate vector `g`. The constrained subdifferential
also takes a feasible set `Q`. The effective domain is defined on an arbitrary domain type. -/

/- The effective domain `dom f` is the set of points where the extended-real-valued function `f`
is finite. -/
#check (@_root_.withTopEffectiveDomain :
  ∀ {X : Type u}, (X → WithTop ℝ) → Set X)

/- A point belongs to `dom f` exactly when the value of `f` there is finite. -/
#check (@_root_.mem_withTopEffectiveDomain_iff :
  ∀ {X : Type u} {f : X → WithTop ℝ} {x : X}, x ∈ dom f ↔ f x < ⊤)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_13.lean
Definition 3.13. The predicate `IsSubgradientAt f x0 g` says that `g` is a subgradient of
the extended-real-valued function `f` at `x0`. The base point lies in `dom f`, and the
affine function `y ↦ f x0 + ⟪g, y - x0⟫` supports `f` from below on `dom f`.
The subdifferential `∂ f(x0)` and constrained subdifferential `∂[Q] f(x0)` collect
the supporting vectors in their respective settings. -/
#check (@_root_.IsSubgradientAt :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → V → V → Prop)

/- The subdifferential `∂ f(x0)` is the set of all subgradients of `f` at `x0`. -/
#check (@_root_.WithTopConvexAnalysis.subdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → V → Set V)

/- Membership in the unconstrained subdifferential is exactly the owner predicate
`IsSubgradientAt f x0 g`. -/
#check (@_root_.mem_subdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {x0 g : V},
    g ∈ ∂ f(x0) ↔ IsSubgradientAt f x0 g)

/- The constrained subdifferential `∂[Q] f(x0)` consists of the vectors whose affine
lower-support inequality holds on the feasible set `Q`, with `x0 ∈ Q ∩ dom f`. -/
#check (@_root_.constrainedSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    Set V → (V → WithTop ℝ) → V → Set V)

/- Membership in the constrained subdifferential unfolds to feasibility of `x0` together with the
affine lower-support inequality on `Q`. -/
#check (@_root_.mem_constrainedSubdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Set V} {f : V → WithTop ℝ} {x0 g : V},
    g ∈ ∂[Q] f(x0) ↔
      x0 ∈ Q ∧
        x0 ∈ dom f ∧
        ∀ ⦃y : V⦄, y ∈ Q →
          f y ≥ f x0 + (inner ℝ g (y - x0) : WithTop ℝ))
