/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_6_1

namespace SunYuan

/-- Specialization to the codomain of the composite objective in §14.6. -/
theorem convexOn_univ_locallyLipschitzAt_fin {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m))
    (h_convex : ConvexOn ℝ Set.univ h) :
    LocallyLipschitzAt h y :=
  _root_.convexOn_univ_locallyLipschitzAt h y h_convex

theorem locallyLipschitzAt_sub {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : LocallyLipschitzAt u x) (hv : LocallyLipschitzAt v x) :
    LocallyLipschitzAt (fun y ↦ u y - v y) x :=
  hu.sub hv

end SunYuan
