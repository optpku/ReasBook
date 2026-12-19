/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Remark_3_1_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.FenchelPrimalExtension
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.RealProdL2
import ReasLib.Analysis.Convex.PerspectiveSquare

open WithTopConvexAnalysis
open scoped Gradient WithTopConvexAnalysis

/- Proposition 5.0.28 considers the perspective of the scalar square on the cone of pairs
with positive first coordinate together with the origin. Its extension by `+∞` has the
whole cone as its effective domain. The origin is a boundary point, and the gradient image
is taken over the interior of that domain using the Euclidean `L²` structure on real pairs.
-/

#check (_root_.PerspectiveSquare.zero_mem_dom :
  (0 : ℝ × ℝ) ∈ dom (fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
      (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ)))))

#check (_root_.PerspectiveSquare.apply_of_pos :
  ∀ {z : ℝ × ℝ}, 0 < z.1 →
    (fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
      (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ)))) z = ((z.2 ^ (2 : ℕ) / z.1 : ℝ) : WithTop ℝ))

#check (_root_.PerspectiveSquare.dom_extension :
  dom (fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
      (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ)))) = (perspectiveCone ℝ : Set (ℝ × ℝ)))

#check (_root_.PerspectiveSquare.interior_dom_extension :
  interior (dom (fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
      (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ))))) = {z : ℝ × ℝ | 0 < z.1})

#check (_root_.PerspectiveSquare.gradient_eq_of_pos :
  ∀ {z : ℝ × ℝ}, 0 < z.1 →
    @gradient ℝ (ℝ × ℝ) _ (L2Prod.normedAddCommGroupToProd ℝ ℝ)
      (L2Prod.innerProductSpaceToProd ℝ ℝ) (L2Prod.completeSpaceToProd ℝ ℝ)
      (withTopRealPart (fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
      (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ))))) z =
        (-((z.2 / z.1) ^ (2 : ℕ)), (2 : ℝ) * (z.2 / z.1)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_28.lean
The image of the Euclidean gradient over the interior of the effective domain is the
parabola `g₁ = -g₂² / 4`.
-/
#check (_root_.PerspectiveSquare.gradient_image_eq_parabola :
  (fun z : ℝ × ℝ ↦
    @gradient ℝ (ℝ × ℝ) _ (L2Prod.normedAddCommGroupToProd ℝ ℝ)
      (L2Prod.innerProductSpaceToProd ℝ ℝ) (L2Prod.completeSpaceToProd ℝ ℝ)
      (withTopRealPart (fenchelPrimalExtension (perspectiveCone ℝ : Set (ℝ × ℝ))
      (perspectiveTransform (fun y : ℝ ↦ y ^ (2 : ℕ))))) z) '' {z : ℝ × ℝ | 0 < z.1} =
    {g : ℝ × ℝ | g.1 = -(g.2 ^ (2 : ℕ)) / 4})
