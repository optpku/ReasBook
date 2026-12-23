/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_1
import ReasLib.Analysis.InnerProductSpace.CoordinateLipschitz

open scoped NesterovInfinity

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_3_4.lean
Definition 1.3.4 defines the textbook class `𝒫∞[n, L]` of real-valued objectives
on Euclidean space that are `L`-Lipschitz on `B_n = [0,1]^n` in the `ℓ∞`
geometry. Under the Euclidean coordinate equivalence, the box becomes
the pointwise interval from zero to one, and membership becomes a
`LipschitzOnWith` bound on the transported objective. Equivalently, the
absolute increment between any two points in `B_n` is at most `L` times
the coordinate sup norm of their displacement. -/
#check (_root_.linftyLipschitzClass :
  (n : ℕ) → NNReal → Set (EuclideanSpace ℝ (Fin n) → ℝ))

#check (_root_.mem_linftyLipschitzClass_iff_lipschitzOnWith :
  ∀ {n : ℕ} {L : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    f ∈ 𝒫∞[n, L] ↔ LipschitzOnWith L (f ∘ (EuclideanSpace.equiv (Fin n) ℝ).symm)
      (Set.Icc (0 : Fin n → ℝ) 1))

#check (_root_.mem_linftyLipschitzClass_iff :
  ∀ {n : ℕ} {L : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    f ∈ 𝒫∞[n, L] ↔
      ∀ x ∈ zeroOneBox n, ∀ y ∈ zeroOneBox n, |f x - f y| ≤ (L : ℝ) * ‖x - y‖∞)

#check (_root_.abs_sub_le_mul_linftyNorm :
  ∀ {n : ℕ} {L : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ}, f ∈ 𝒫∞[n, L] →
    ∀ {x y : EuclideanSpace ℝ (Fin n)}, x ∈ zeroOneBox n → y ∈ zeroOneBox n →
      |f x - f y| ≤ (L : ℝ) * ‖x - y‖∞)
