/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop


open scoped WithTopConvexAnalysis

universe u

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
