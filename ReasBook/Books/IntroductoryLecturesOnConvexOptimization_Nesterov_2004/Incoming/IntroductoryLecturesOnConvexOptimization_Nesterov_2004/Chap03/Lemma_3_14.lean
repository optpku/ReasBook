/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopSupremum

open Set
open scoped WithTopConvexAnalysis

universe u v

/- Lemma 3.14 [Chapter3_2.json:8] concerns pointwise suprema over an index subset and constrained
subdifferentials of `WithTop ℝ`-valued functions. The two clauses establish closed-convex stability
and an inclusion from the convex hull of the active slices' subdifferentials. -/

/- The active parameter set `I(x)` consists of the indices in `Δ` that attain the pointwise
supremum at `x`. -/
#check (_root_.pointwiseSupremumOnActiveIndices :
    ∀ {ι : Type u} {X : Type v}, Set ι → (X → ι → WithTop ℝ) → X → Set ι)

#check (_root_.mem_pointwiseSupremumOnActiveIndices_iff :
    ∀ {ι : Type u} {X : Type v} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι},
      y ∈ pointwiseSupremumOnActiveIndices Δ φ x ↔
        y ∈ Δ ∧ φ x y = pointwiseSupremumOn Δ φ x)

#check (_root_.ClosedConvexOn.slice_le_pointwiseSupremumOn :
    ∀ {ι : Type u} {X : Type v} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι},
      y ∈ Δ → φ x y ≤ pointwiseSupremumOn Δ φ x)

/- Lemma 3.14 [Chapter3_2.json:8] (1): if `Δ` is nonempty and every slice `x ↦ φ(x, y)` with
`y ∈ Δ` is closed and convex on `Q`, then the pointwise supremum is closed and convex on its
effective domain `pointwiseSupremumOnEffectiveDomain Q Δ φ`. -/
#check (_root_.ClosedConvexOn.pointwise_sSup :
    ∀ {ι : Type u} {X : Type v} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
      {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ},
      Δ.Nonempty →
      (∀ y ∈ Δ, ClosedConvexOn Q (fun x ↦ φ x y)) →
      ClosedConvexOn (pointwiseSupremumOnEffectiveDomain Q Δ φ) (pointwiseSupremumOn Δ φ))

#check (_root_.WithTopConvexAnalysis.mem_constrainedSubdifferential_pointwiseSupremumOn_of_active :
    ∀ {ι : Type u} {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E} {y : ι} {g : E},
      x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ →
      y ∈ pointwiseSupremumOnActiveIndices Δ φ x →
      g ∈ ∂[Q] (fun z ↦ φ z y) (x) →
      g ∈ ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x))

#check (@_root_.WithTopConvexAnalysis.convex_constrainedSubdifferential :
    ∀ {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Q : Set E} {f : E → WithTop ℝ} {x : E},
      Convex ℝ (∂[Q] f(x)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_14.lean
Lemma 3.14 [Chapter3_2.json:8] (2): at each finite point of the pointwise supremum in `Q`, its
constrained subdifferential on the finite-value domain inside `Q` contains the convex hull of
the union of the active slices' constrained subdifferentials on `Q`.
Each active slice gives a support inequality for the supremum, and convexity extends the
inclusion from the union to its convex hull. -/
#check (_root_.WithTopConvexAnalysis.convexHull_activeSubdifferentials_subset_pointwiseSupremumOn :
    ∀ {ι : Type u} {E : Type v} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
      {Q : Set E} {Δ : Set ι} {φ : E → ι → WithTop ℝ} {x : E},
      x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ →
      convexHull ℝ
          (⋃ y ∈ pointwiseSupremumOnActiveIndices Δ φ x, ∂[Q] (fun z ↦ φ z y) (x)) ⊆
        ∂[pointwiseSupremumOnEffectiveDomain Q Δ φ] (pointwiseSupremumOn Δ φ) (x))
