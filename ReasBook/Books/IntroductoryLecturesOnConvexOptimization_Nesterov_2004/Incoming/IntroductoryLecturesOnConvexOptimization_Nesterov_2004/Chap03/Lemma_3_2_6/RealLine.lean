/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_54
import ReasLib.MeasureTheory.Integral.Centroid

noncomputable section

open MeasureTheory

theorem centeredInterval_leftHalf_ratio_le_one_sub_exp_neg_one
    {a b : ℝ} (hab : a ≤ b) (hcenter : (⨍ x in Set.Icc a b, x) = 0) :
    (volume (Set.Icc a b ∩ Set.Iic 0)).toReal / (volume (Set.Icc a b)).toReal ≤
      1 - Real.exp (-1) :=
  Real.volumeRatio_Icc_inter_Iic_le_of_setAverage_zero hab hcenter

theorem convexReal_leftHalf_ratio_le_one_sub_exp_neg_one_of_setAverage_zero
    (A : Set ℝ) (hA_convex : Convex ℝ A) (hA_finite : volume A ≠ ⊤) (hA_pos : volume A ≠ 0)
    (hA_center : (⨍ t in A, t) = 0) :
    (volume (A ∩ Set.Iic 0)).toReal / (volume A).toReal ≤ 1 - Real.exp (-1) :=
  Convex.volumeRatio_inter_Iic_le_of_setAverage_zero A hA_convex hA_finite hA_pos hA_center

#check (_root_.Real.volumeRatio_Icc_inter_Iic_le_of_setAverage_zero :
  ∀ {a b : ℝ}, a ≤ b → (⨍ x in Set.Icc a b, x) = 0 →
    (volume (Set.Icc a b ∩ Set.Iic 0)).toReal / (volume (Set.Icc a b)).toReal ≤
      1 - Real.exp (-1))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2_6/RealLine.lean
The nonpositive volume fraction for a convex real set with zero Lebesgue centroid is bounded
using the interval between its infimum and supremum. -/
#check (_root_.Convex.volumeRatio_inter_Iic_le_of_setAverage_zero :
  ∀ (A : Set ℝ), Convex ℝ A → volume A ≠ ⊤ → volume A ≠ 0 → (⨍ t in A, t) = 0 →
    (volume (A ∩ Set.Iic 0)).toReal / (volume A).toReal ≤ 1 - Real.exp (-1))
