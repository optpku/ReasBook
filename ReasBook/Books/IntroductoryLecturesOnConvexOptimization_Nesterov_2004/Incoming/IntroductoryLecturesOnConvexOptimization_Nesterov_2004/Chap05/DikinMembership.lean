/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_5

open scoped HessianLocalNorm DikinEllipsoidNotation

namespace IsSelfConcordantOnWith

/-- Nonnegative-parameter version of Theorem 5.1.5. Membership itself excludes
the zero parameter. Closed convexity is the standing assumption of §5.1.3. -/
theorem mem_domain_of_mem_reciprocal_dikin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D : Set E} {f : E → ℝ} {m : NNReal}
    (hc : ClosedConvexFunction (fenchelPrimalExtension D f))
    (hs : IsSelfConcordantOnWith D m f)
    {x y : E} (hx : x ∈ D)
    (hy : y ∈ W⁰[f; x](1 / (m : ℝ))) : y ∈ D := by
  have hm : m ≠ 0 := by
    rintro rfl
    have h := (mem_openDikinEllipsoid_iff f x y _).mp hy
    exact (not_lt_of_ge (hessianLocalNorm_nonneg f x (y - x))) (by simpa using h)
  exact openDikinEllipsoid_inv_constant_subset (Mf := Units.mk0 m hm) hc hs hx hy

end IsSelfConcordantOnWith
