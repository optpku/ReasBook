/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import ReasLib.Analysis.InnerProductSpace.MetricProjection

noncomputable section

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

-- Primary domain: nearest-point projections onto complete convex sets in real inner product
-- spaces.
-- Owner sampling:
-- * `exists_norm_eq_iInf_of_complete_convex` in mathlib supplies the primitive existence theorem.
-- * `norm_eq_iInf_iff_real_inner_le_zero` in mathlib is the canonical minimizer characterization.
-- * Chapter 1 already establishes uniqueness for this same minimizer notion, so the public owner
--   here keeps only the primitive data `X`, `X.Nonempty`, `IsComplete X`, and `Convex ℝ X`.
-- Membership and distance-minimizing properties are derived API.

#check @_root_.nearestPointProjection

#check @_root_.nearestPointProjection_mem

/-- The value `nearestPointProjection X hX_nonempty hX_complete hX_convex x` attains the source
distance minimum over `X`. -/
theorem norm_sub_nearestPointProjection_eq_iInf
    (X : Set F) (hX_nonempty : X.Nonempty) (hX_complete : IsComplete X)
    (hX_convex : Convex ℝ X) (x : F) :
    ‖x - nearestPointProjection X hX_nonempty hX_complete hX_convex x‖ =
      ⨅ z : X, ‖x - z‖ := by
  simpa [nearestPointProjection] using!
    (Classical.choose_spec <|
      exists_norm_eq_iInf_of_complete_convex hX_nonempty hX_complete hX_convex x).2

#check @_root_.nearestPointProjection_spec

#check @_root_.real_inner_sub_nearestPointProjection_le_zero

#check @_root_.nearestPointProjection_eq_self

#check @_root_.nearestPointProjection_eq_self_iff

#check @_root_.nearestPointProjection_congr

#print axioms nearestPointProjection

end
