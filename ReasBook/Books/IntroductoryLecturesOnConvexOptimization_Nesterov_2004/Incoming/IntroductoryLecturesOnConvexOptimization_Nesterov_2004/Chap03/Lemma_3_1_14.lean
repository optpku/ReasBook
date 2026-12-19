/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopSupremum

noncomputable section

open Set
open scoped WithTopConvexAnalysis

universe u v

/- The active parameter set `I(x)` consists of the indices in `Δ` whose slice value equals
the pointwise supremum at `x`. -/
#check (_root_.pointwiseSupremumOnActiveIndices :
    ∀ {ι : Type u} {X : Type v}, Set ι → (X → ι → WithTop ℝ) → X → Set ι)

#check (_root_.mem_pointwiseSupremumOnActiveIndices_iff :
    ∀ {ι : Type u} {X : Type v} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι},
      y ∈ pointwiseSupremumOnActiveIndices Δ φ x ↔
        y ∈ Δ ∧ φ x y = pointwiseSupremumOn Δ φ x)

/- Every admissible slice value lies below the pointwise supremum because it belongs to the
image set defining that supremum. -/
#check (_root_.ClosedConvexOn.slice_le_pointwiseSupremumOn :
    ∀ {ι : Type u} {X : Type v} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι},
      y ∈ Δ → φ x y ≤ pointwiseSupremumOn Δ φ x)

/- At a finite base point in `Q`, the lower support inequality for an active slice
transfers to the supremum on its finite-value domain inside `Q`. -/
#check (_root_.WithTopConvexAnalysis.mem_constrainedSubdifferential_pointwiseSupremumOn_of_active :
    ∀ {ι : Type u} {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E} {y : ι} {g : E},
      x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ →
      y ∈ pointwiseSupremumOnActiveIndices Δ φ x →
      g ∈ ∂[Q] (fun z ↦ φ z y) (x) →
      g ∈ ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x))

/- A constrained subdifferential is convex in the subgradient variable. At finite comparison
points, convex combinations preserve the real support bounds. At infinite comparison
points, the bounds hold because the function value is `⊤`. -/
#check (@_root_.WithTopConvexAnalysis.convex_constrainedSubdifferential :
    ∀ {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Q : Set E} {f : E → WithTop ℝ} {x : E},
      Convex ℝ (∂[Q] f(x)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_14.lean
At each point of `pointwiseSupremumOnEffectiveDomain Q Δ φ`, the constrained subdifferential
of the pointwise supremum on that domain contains the convex hull of the union of the
active slices' constrained subdifferentials on `Q`. An active slice agrees with the
supremum at the base point and lies below it at every comparison point in `Q`, so its
lower support inequality also holds for the supremum on the finite-value domain.
Convexity extends the inclusion from the union to its convex hull.

The separate closed-convexity clause is `ClosedConvexOn.pointwise_sSup`, checked in
`Theorem_3_1_8`. It assumes that `Δ` is nonempty and each admissible slice is closed
and convex on `Q`. -/
#check (_root_.WithTopConvexAnalysis.convexHull_activeSubdifferentials_subset_pointwiseSupremumOn :
    ∀ {ι : Type u} {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E},
      x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ →
      convexHull ℝ
          (⋃ y ∈ pointwiseSupremumOnActiveIndices Δ φ x, ∂[Q] (fun z ↦ φ z y) (x)) ⊆
        ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x))

variable {ι : Type u} {X : Type v}

/-- The active parameter set `I(x)` for the subset-indexed pointwise supremum over `Δ`. -/
abbrev activePointwiseSupremumOnIndices
    (Δ : Set ι) (φ : X → ι → WithTop ℝ) (x : X) : Set ι :=
  pointwiseSupremumOnActiveIndices Δ φ x

/-- Membership in `activePointwiseSupremumOnIndices Δ φ x` means that `y ∈ Δ` attains the
pointwise supremum value at `x`. -/
@[simp]
theorem mem_activePointwiseSupremumOnIndices_iff
    {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι} :
    y ∈ activePointwiseSupremumOnIndices Δ φ x ↔
      y ∈ Δ ∧ φ x y = pointwiseSupremumOn Δ φ x :=
  mem_pointwiseSupremumOnActiveIndices_iff

variable {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constrained subdifferential at `x` is convex in the subgradient variable. -/
lemma convex_constrainedSubdifferential
    {Q : Set E} {f : E → WithTop ℝ} {x : E} :
    Convex ℝ (∂[Q] f(x)) :=
  WithTopConvexAnalysis.convex_constrainedSubdifferential

/-- At a finite point in `Q` of the pointwise supremum, the convex hull of the union of
the active slices' subdifferentials on `Q` lies in the supremum's subdifferential on its
finite-value domain inside `Q`. -/
theorem convexHull_activePointwiseSupremumOnSubdifferentials_subset
    {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E}
    (hx : x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ) :
    convexHull ℝ
        (⋃ y ∈ activePointwiseSupremumOnIndices Δ φ x,
          ∂[Q] (fun z ↦ φ z y)(x)) ⊆
      ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x) := by
  exact WithTopConvexAnalysis.convexHull_activeSubdifferentials_subset_pointwiseSupremumOn hx

end
