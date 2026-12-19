/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_10_18
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_3_2
import ReasLib.Analysis.InnerProductSpace.ProdL2
import ReasLib.Analysis.Convex.ConeCompositionBarrier.Joint

/-! # Euclidean product coordinates for Theorem 5.4.4 -/

noncomputable section

namespace ConeCoordinates

attribute [scoped instance 10000] L2Prod.seminormedAddCommGroupToProd
attribute [scoped instance 10000] L2Prod.normedAddCommGroupToProd
attribute [scoped instance 10000] L2Prod.normedSpaceToProd
attribute [scoped instance 10000] L2Prod.innerProductSpaceToProd
attribute [scoped instance 10000] L2Prod.completeSpaceToProd

variable (X Y Z : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def first : X × Z →L[ℝ] X := ⟨LinearMap.fst ℝ X Z, continuous_fst⟩

def insert : Y →L[ℝ] Y × Z := ⟨LinearMap.inl ℝ Y Z, continuous_id.prodMk continuous_const⟩

def other : X × Z →L[ℝ] Y × Z :=
  ⟨(LinearMap.inr ℝ Y Z).comp (LinearMap.snd ℝ X Z), continuous_const.prodMk continuous_snd⟩

open ConvexAnalysis.ConeGraph

variable {X Y Z}

theorem graph_eq (ξ : X → Y) :
    graph (first X Z) (insert Y Z) (other X Y Z) ξ = fun x => (ξ x.1, x.2) := by
  funext x
  change (ξ x.1, (0 : Z)) + ((0 : Y), x.2) = _
  simp

theorem fst_mem {Q : Set X} {K : ConvexCone ℝ Y} {ξ : X → Y} {Q₂ : Set (Y × Z)}
    {x : X × Z} (hx : x ∈ interior (coneCompositionFeasibleSet Q K ξ Q₂)) :
    x.1 ∈ interior Q := by
  change x ∈ (Prod.fst : X × Z → X) ⁻¹' interior Q
  rw [isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst]
  have hsub : coneCompositionFeasibleSet Q K ξ Q₂ ⊆ (Prod.fst : X × Z → X) ⁻¹' Q := by
    rintro x ⟨_,h,_⟩
    exact h
  exact interior_mono hsub hx

end ConeCoordinates
