/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_1
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

noncomputable section

section

variable {n m : ℕ}

namespace EqualityConstrainedProblem

/-- The source-facing equality-constrained KKT owner is equivalent to the canonical Chapter 8
KKT owner on the Chapter 10 equality-only bridge
`problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem`. -/
theorem isKKTPoint_iff_toConstrainedOptimizationProblem_isKKTPoint
    (problem : EqualityConstrainedProblem n m)
    (xStar : LagrangeNewtonPoint n)
    (lamStar : LagrangeNewtonMultiplier m) :
    problem.IsKKTPoint xStar lamStar ↔
      let constrainedProblem := problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem
      constrainedProblem.IsKKTPoint xStar.ofLp lamStar.ofLp := by
  have hPenaltyLagrangianEq :
      (fun x : LagrangeNewtonPoint n ↦ problem.toStandardPenaltyProblem.lagrangian x lamStar) =
        fun x : LagrangeNewtonPoint n ↦ problem.lagrangian x lamStar := by
    funext x
    rw [StandardPenaltyProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [EqualityConstrainedProblem.toStandardPenaltyProblem]
  constructor
  · intro h
    change
      problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.IsKKTPoint
        xStar.ofLp lamStar.ofLp
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (problem.mem_toStandardPenaltyProblem_iff xStar).2 h.feasible
    · intro i hi
      exact (Nat.not_le_of_lt i.2 hi).elim
    · simpa [problem.toStandardPenaltyProblem.euclideanLagrangian_eq_lagrangian lamStar,
        hPenaltyLagrangianEq] using h.stationarity
    · intro i hi
      exact (Nat.not_le_of_lt i.2 hi).elim
  · intro h
    change
      problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.IsKKTPoint
        xStar.ofLp lamStar.ofLp at h
    refine ⟨?_, ?_⟩
    · exact (problem.mem_toStandardPenaltyProblem_iff xStar).1 h.feasible
    · simpa [problem.toStandardPenaltyProblem.euclideanLagrangian_eq_lagrangian lamStar,
        hPenaltyLagrangianEq] using h.stationarity

/-- For an equality-constrained problem, the Chapter 10 Lagrange-multiplier owner on the
equality-only bridge `problem.toStandardPenaltyProblem` recovers the native Chapter 12 KKT
owner `problem.IsKKTPoint`. -/
theorem isKKTPoint_of_toStandardPenaltyProblem_isLagrangeMultiplier
    {problem : EqualityConstrainedProblem n m}
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    (h : problem.toStandardPenaltyProblem.IsLagrangeMultiplier xStar lamStar) :
    problem.IsKKTPoint xStar lamStar := by
  exact
    (problem.isKKTPoint_iff_toConstrainedOptimizationProblem_isKKTPoint xStar lamStar).2
      h.toIsKKTPoint

/-- An equality-constrained KKT point gives the canonical Chapter 10 Lagrange-multiplier owner
on the equality-only bridge as soon as the Euclidean Lagrangian is differentiable at the
point. -/
theorem IsKKTPoint.toIsLagrangeMultiplier
    {problem : EqualityConstrainedProblem n m}
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    (h : problem.IsKKTPoint xStar lamStar)
    (hLagrangianDifferentiableAt :
      DifferentiableAt ℝ
        (fun x : LagrangeNewtonPoint n ↦ problem.lagrangian x lamStar)
        xStar) :
    problem.toStandardPenaltyProblem.IsLagrangeMultiplier xStar lamStar := by
  exact
    ⟨(problem.isKKTPoint_iff_toConstrainedOptimizationProblem_isKKTPoint xStar lamStar).1 h,
      hLagrangianDifferentiableAt⟩

/-- Under the global `C¹` assumptions used later in Chapter 12, an equality-constrained KKT
point yields the Chapter 10 Lagrange-multiplier owner for the equality-only bridge
`problem.toStandardPenaltyProblem`. This is a thin `ContDiff` companion to the primitive
differentiability bridge `problem.IsKKTPoint.toIsLagrangeMultiplier`. -/
theorem IsKKTPoint.toIsLagrangeMultiplier_of_contDiff
    {problem : EqualityConstrainedProblem n m}
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    (h : problem.IsKKTPoint xStar lamStar)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    : problem.toStandardPenaltyProblem.IsLagrangeMultiplier xStar lamStar := by
  refine h.toIsLagrangeMultiplier ?_
  have hObjectiveContDiffAt : ContDiffAt ℝ 1 problem.objective xStar :=
    hObjectiveC1.contDiffAt
  have hMultiplierContDiffAt :
      ContDiffAt ℝ 1
        (fun x : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lamStar i * problem.constraint i x)
        xStar := by
    refine ContDiffAt.sum ?_
    intro i _
    exact contDiffAt_const.mul (hConstraintC1 i).contDiffAt
  have hLagrangianContDiffAt :
      ContDiffAt ℝ 1 (fun x : LagrangeNewtonPoint n ↦ problem.lagrangian x lamStar) xStar := by
    simpa [EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveContDiffAt.sub hMultiplierContDiffAt
  exact hLagrangianContDiffAt.differentiableAt (by norm_num)

end EqualityConstrainedProblem

end
