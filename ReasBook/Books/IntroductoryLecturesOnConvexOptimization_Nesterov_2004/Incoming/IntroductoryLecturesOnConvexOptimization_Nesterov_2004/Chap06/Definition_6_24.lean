/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import ReasLib.Analysis.Convex.BoxSmoothing

open scoped BigOperators
open ReasLib.Analysis.Convex.BoxSmoothing

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_24.lean
Definition 6.24 specializes the regularized primal supremum to the coordinatewise unit
box Q₂, with affine offset pairing and row-norm-weighted quadratic prox-function d₂.
The presentation in ℝᵐ is recovered with ι = Fin m.
-/
#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.objective :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι],
    (ι → StrongDual ℝ E) → EuclideanSpace ℝ ι → {μ : ℝ // 0 < μ} → E → ℝ)

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.dualBox :
  ∀ {ι : Type v}, Set (EuclideanSpace ℝ ι))

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.mem_dualBox_iff :
  ∀ {ι : Type v} {u : EuclideanSpace ℝ ι},
    u ∈ dualBox ↔ ∀ j : ι, |u j| ≤ (1 : ℝ))

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.proxFunction :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι],
    (ι → StrongDual ℝ E) → EuclideanSpace ℝ ι → ℝ)

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.proxFunction_apply :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a : ι → StrongDual ℝ E) (u : EuclideanSpace ℝ ι),
    proxFunction a u = (1 / 2 : ℝ) * ∑ j : ι, ‖a j‖ * (u j) ^ (2 : ℕ))

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.offsetPenalty :
  ∀ {ι : Type v} [Fintype ι], EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.rowMap :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι],
    (ι → StrongDual ℝ E) → (E →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι)))

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.rowMap_apply :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a : ι → StrongDual ℝ E) (x : E) (u : EuclideanSpace ℝ ι),
    rowMap a x u = ∑ j : ι, a j x * u j)

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.maximand_apply :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ})
    (x : E) (u : EuclideanSpace ℝ ι),
    smoothedPrimalObjectiveMaximand (rowMap a) (offsetPenalty b) (proxFunction a) (μ : ℝ) x u =
      (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u)

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.objective_def :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}),
    objective a b μ =
      smoothedPrimalObjective (rowMap a) dualBox 0 (offsetPenalty b) (proxFunction a) (μ : ℝ))

#check (_root_.ReasLib.Analysis.Convex.BoxSmoothing.objective_apply :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (a : ι → StrongDual ℝ E) (b : EuclideanSpace ℝ ι) (μ : {μ : ℝ // 0 < μ}) (x : E),
    objective a b μ x =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        (∑ j : ι, (a j x - b j) * u j) - (μ : ℝ) * proxFunction a u) '' dualBox))
