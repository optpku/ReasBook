/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.MetricProjection

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_5_extra_1.lean
Chapter 11 Definition 11.5-extra-1. The nearest-point projection is the map
`x ↦ P(x) = arg min {‖z - x‖ | z ∈ X}` on a nonempty complete convex set `X`.
Existence and the variational characterization come from mathlib, and uniqueness
is the nearest-point property discussed in Chapter 1. -/
#check (_root_.nearestPointProjection :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X), F → F)

#check (_root_.nearestPointProjection_mem :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x : F),
    nearestPointProjection X hX_nonempty hX_complete hX_convex x ∈ X)

#check (_root_.norm_sub_metricProjectionOfComplete_eq_iInf :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x : F),
    ‖x - nearestPointProjection X hX_nonempty hX_complete hX_convex x‖ =
      ⨅ z : X, ‖x - z‖)

#check (_root_.nearestPointProjection_spec :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x : F),
    nearestPointProjection X hX_nonempty hX_complete hX_convex x ∈ X ∧
      ‖x - nearestPointProjection X hX_nonempty hX_complete hX_convex x‖ =
        ⨅ z : X, ‖x - z‖)

#check (_root_.real_inner_sub_nearestPointProjection_le_zero :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x z : F) (hz : z ∈ X),
    inner ℝ
        (x - nearestPointProjection X hX_nonempty hX_complete hX_convex x)
        (z - nearestPointProjection X hX_nonempty hX_complete hX_convex x) ≤ 0)

#check (_root_.nearestPointProjection_eq_self :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) {x : F} (hx : x ∈ X),
    nearestPointProjection X hX_nonempty hX_complete hX_convex x = x)

#check (_root_.nearestPointProjection_eq_self_iff :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) {x : F},
    nearestPointProjection X hX_nonempty hX_complete hX_convex x = x ↔ x ∈ X)

#check (_root_.nearestPointProjection_congr :
  ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (hX_nonempty' : X.Nonempty) (hX_complete' : IsComplete X)
    (hX_convex' : Convex ℝ X) (x : F),
    nearestPointProjection X hX_nonempty hX_complete hX_convex x =
      nearestPointProjection X hX_nonempty' hX_complete' hX_convex' x)
