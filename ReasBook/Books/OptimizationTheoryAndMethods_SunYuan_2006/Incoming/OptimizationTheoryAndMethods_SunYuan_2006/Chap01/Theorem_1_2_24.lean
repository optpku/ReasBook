/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import ReasLib.Analysis.Calculus.FDeriv.Estimates

open scoped Interval NNReal

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_24.lean
Theorem 1.2.24. The three first-order linearization-error bounds use the supremum
of derivative deviations along a segment, or a Lipschitz constant times the
maximum or arithmetic mean of the endpoint distances from the base point.
The source's `ℝⁿ → ℝᵐ` statement is the Euclidean specialization of these real
normed-space estimates. The general derivative-field estimate associated with
Definition 1.2.28 supplies the segment bound for the `C¹` specialization.
-/
#check (@_root_.norm_sub_sub_fderiv_le_sSup :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : Set E) (F : E → G)
    {u v x : E}
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hF : ContDiffOn ℝ 1 F D)
    (_hu : u ∈ D)
    (_hv : v ∈ D)
    (_hx : x ∈ D),
    ‖F u - F v - (fderiv ℝ F x) (u - v)‖ ≤
      sSup ((fun t : ℝ ↦ ‖fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x‖) ''
        Set.Icc (0 : ℝ) 1) * ‖u - v‖)

#check (@_root_.norm_sub_sub_fderiv_le_mul_max :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : Set E) (F : E → G) (x : E) (γ : NNReal)
    (_hD_open : IsOpen D) (_hD_convex : Convex ℝ D)
    (_hF : ContDiffOn ℝ 1 F D) (_hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    {u v : E} (_hu : u ∈ D) (_hv : v ∈ D) (_hx : x ∈ D),
    ‖F u - F v - (fderiv ℝ F x) (u - v)‖ ≤
      (γ : ℝ) * max ‖u - x‖ ‖v - x‖ * ‖u - v‖)

#check (@_root_.norm_sub_sub_fderiv_le_mul_average :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : Set E) (F : E → G) (γ : NNReal) {u v x : E}
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hF : ContDiffOn ℝ 1 F D)
    (_hu : u ∈ D)
    (_hv : v ∈ D)
    (_hx : x ∈ D)
    (_hLip : LipschitzOnWith γ (fderiv ℝ F) D),
    ‖F u - F v - (fderiv ℝ F x) (u - v)‖ ≤
      (γ : ℝ) * ((‖u - x‖ + ‖v - x‖) / 2) * ‖u - v‖)

#check (@_root_.apply_sub_sub_fderiv_eq_segmentIntegral :
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D : Set E) (F : E → G) {u v x : E}
    (_hD_open : IsOpen D)
    (_hD_convex : Convex ℝ D)
    (_hF : ContDiffOn ℝ 1 F D)
    (_hu : u ∈ D) (_hv : v ∈ D)
    (g : G →L[ℝ] ℝ),
    g (F u - F v - (fderiv ℝ F x) (u - v)) =
      ∫ t in 0..1, (g.comp (fderiv ℝ F (v + t • (u - v)) - fderiv ℝ F x)) (u - v))
