/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.UnitPath

/-! # Initialization at an analytic center, followed by the actual short steps -/

open scoped Gradient

noncomputable section

namespace UnitPenaltyPath

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D : Set E} {ν : NNReal} {F : E → ℝ} {c : E}
  [hs : IsSelfConcordantBarrierOnWith D ν F]
  [hp : HasPositiveDefiniteHessianOn D F]
  [hcl : Fact (ClosedConvexFunction (fenchelPrimalExtension D F))]

/-- The equations of the orbit are derived by iterating the admissible
one-step construction. No trajectory is required as input. -/
theorem exists_orbit_at_center (hc : c ≠ 0) (z : D) (hm : IsMinOn F D (z : E)) :
    Nonempty (BarrierPathFollowingOrbit c F ν z beta gamma) := by
  have hd := HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (f := F) z.2
  have hg : ∇ F (z : E) = 0 :=
    (hm.isLocalMin (hs.toIsStandardSelfConcordantOn.isOpen_domain.mem_nhds z.2)).gradient_eq_zero
  have hb : hessianDualNormVector F z hd (∇ F z) ≤ beta := by
    rw [hg, hessianDualNormVector_def, inner_zero_left, Real.sqrt_zero]
    exact short.beta_nonneg
  have hr : barrierPathFollowingResidualNorm F c 0 z hd ≤ beta := by
    simpa only [barrierPathFollowingResidualNorm, zero_smul, zero_add] using hb
  let a : State c F D := ⟨z, 0, le_rfl, hd, hr⟩
  choose improve hstep using (fun y : State c F D => exists_next (ν := ν) y hc)
  let x := fun i => improve^[i] a
  have hi (i) : Next (x i) (x (i+1)) := by
    unfold x
    rw [Function.iterate_succ_apply']
    exact hstep _
  exact ⟨⟨fun i => (x i).t, fun i => (x i).x, fun i => (x i).x.2, fun i => (x i).hd,
    rfl, rfl, hb, fun i => (hi i).1, fun i => (hi i).2⟩⟩

end UnitPenaltyPath
