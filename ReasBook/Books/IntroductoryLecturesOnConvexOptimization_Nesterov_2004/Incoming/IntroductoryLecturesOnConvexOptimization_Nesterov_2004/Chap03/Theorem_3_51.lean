/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the LICENSE.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Convex.VolumeRadius

noncomputable section
open MeasureTheory
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]
local notation "dim" => Module.finrank ℝ E

#check (_root_.outer_radius_pos_of_positive_measure :
  ∀ (hdim : 0 < dim) {Q : Set E} {xStar : E} {D : ℝ},
    xStar ∈ Q → 0 < μ.real Q → Q ⊆ Metric.closedBall xStar D → 0 < D)
#check (_root_.comparison_set_contains_domain_of_outer_radius_lt :
  ∀ {Q Sk : Set E} {xStar : E} {D vkStar : ℝ},
    Q ⊆ Metric.closedBall xStar D → Metric.closedBall xStar vkStar ∩ Q ⊆ Sk → D < vkStar → Q ⊆ Sk)
#check (_root_.homothety_image_subset_closedBall_inter_of_convex :
  ∀ {Q : Set E} {xStar : E} {α D : ℝ}, 0 ≤ α → α ≤ 1 → Convex ℝ Q → xStar ∈ Q →
    Q ⊆ Metric.closedBall xStar D → AffineMap.homothety xStar α '' Q ⊆ Metric.closedBall xStar (α * D) ∩ Q)
#check (_root_.measureReal_homothety_image :
  ∀ {Q : Set E} {xStar : E} {α : ℝ}, 0 ≤ α → μ.real (AffineMap.homothety xStar α '' Q) = α ^ dim * μ.real Q)
#check (_root_.alpha_le_volume_ratio_rpow_of_measure_bound :
  ∀ (hdim : 0 < dim) {Q Sk : Set E} {α : ℝ}, 0 < μ.real Q → 0 ≤ α →
    α ^ dim * μ.real Q ≤ μ.real Sk → α ≤ Real.rpow (μ.real Sk / μ.real Q) (1 / (dim : ℝ)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_51.lean
The intrinsic convex-set Haar-volume radius comparison. -/
#check (_root_.inner_ball_radius_le_outer_radius_mul_volume_ratio_rpow_of_convex :
  ∀ (hdim : 0 < dim) {Q Sk : Set E} {xStar : E} {D vkStar : ℝ},
    Convex ℝ Q → xStar ∈ Q → 0 < μ.real Q → 0 < D → vkStar ≤ D →
    Q ⊆ Metric.closedBall xStar D → MeasurableSet Sk → Sk ⊆ Q →
    Metric.closedBall xStar vkStar ∩ Q ⊆ Sk →
    vkStar ≤ D * Real.rpow (μ.real Sk / μ.real Q) (1 / (dim : ℝ)))
