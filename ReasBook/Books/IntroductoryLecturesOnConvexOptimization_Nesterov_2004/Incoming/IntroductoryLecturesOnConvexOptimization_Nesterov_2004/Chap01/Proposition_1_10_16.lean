/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_10_18
import ReasLib.Analysis.Convex.Barrier

open Set

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_10_16.lean
Nesterov, Proposition 1.10.16. If two barrier functions have a nonempty common interior,
their sum after restriction along the two canonical inclusions is a barrier function
for the intersection.
-/
#check (_root_.IsBarrierFunctionOn.add_inter :
  ∀ {α : Type u} [TopologicalSpace α] {𝓕₁ 𝓕₂ : Set α}
    (F₁ : C(interior 𝓕₁, ℝ)) (F₂ : C(interior 𝓕₂, ℝ)),
    IsBarrierFunctionOn 𝓕₁ F₁ →
    IsBarrierFunctionOn 𝓕₂ F₂ →
    (interior (𝓕₁ ∩ 𝓕₂)).Nonempty →
    IsBarrierFunctionOn (𝓕₁ ∩ 𝓕₂)
      (F₁.comp (ContinuousMap.inclusion (interior_mono (inter_subset_left (t := 𝓕₂)))) +
        F₂.comp (ContinuousMap.inclusion (interior_mono (inter_subset_right (s := 𝓕₁))))))

#check (_root_.IsBarrierFunctionOn.instAddInter :
  ∀ {α : Type u} [TopologicalSpace α] {𝓕₁ 𝓕₂ : Set α}
    (F₁ : C(interior 𝓕₁, ℝ)) (F₂ : C(interior 𝓕₂, ℝ))
    [IsBarrierFunctionOn 𝓕₁ F₁] [IsBarrierFunctionOn 𝓕₂ F₂]
    [Fact ((interior (𝓕₁ ∩ 𝓕₂)).Nonempty)],
    IsBarrierFunctionOn (𝓕₁ ∩ 𝓕₂)
      (F₁.comp (ContinuousMap.inclusion (interior_mono (inter_subset_left (t := 𝓕₂)))) +
        F₂.comp (ContinuousMap.inclusion (interior_mono (inter_subset_right (s := 𝓕₁))))))
