/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4.Counterexample.Model

/-! # The origin is a regular solution with multiplier zero -/

noncomputable section

namespace LagrangeNewtonExample

open scoped Gradient

theorem matrix_apply (x : X) (v : V) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) v =
      v 0 • ∇ con x := by
  ext i
  change ((problem.constraintGradientMatrix x).mulVec v.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, problem, mul_comm,
    EqualityConstrainedProblem.constraintGradientMatrix]

theorem rank : Function.Injective
    (Matrix.toEuclideanLin (problem.constraintGradientMatrix 0)) := by
  intro v w he
  rw [matrix_apply, matrix_apply, grad_con] at he
  have h := congrArg (fun p : X => p 0) he
  ext i
  fin_cases i
  simpa using h

theorem grad_at_zero : gradient problem.objective 0 = 0 := by
  rw [grad_obj, grad_cost, grad_con]
  ext i
  fin_cases i <;> norm_num [normal, lateral, tangentC, r, b]

/-- The Lagrangian gradient with multiplier zero is stationary and the point
is feasible for the unique equality. -/
theorem kkt : problem.toStandardPenaltyProblem.IsLagrangeMultiplier 0 0 := by
  have he : (fun x => problem.toStandardPenaltyProblem.lagrangian x 0) =
      problem.objective := by
    funext x
    simp [StandardPenaltyProblem.lagrangian_eq, EqualityConstrainedProblem.toStandardPenaltyProblem]
  rw [StandardPenaltyProblem.isLagrangeMultiplier_iff, he]
  refine ⟨?_, ?_, smooth.differentiable (by norm_num) 0, grad_at_zero, ?_⟩
  · apply (StandardPenaltyProblem.mem_feasibleSet_iff _ _).2
    constructor
    · intro i _
      change con 0 = 0
      simp [con, c, r]
    · intro i hi
      change 1 ≤ i.val at hi
      omega
  · intro i _
    simp
  · intro i _
    simp

theorem tangency {p : X}
    (hp : p ∈ problem.toStandardPenaltyProblem.linearizedFeasibleDirectionSet 0) :
    p 0 = 0 := by
  have he := ((StandardPenaltyProblem.mem_linearizedFeasibleDirectionSet_iff _ _ _).mp hp).2.2.1
      0 (show (0:ℕ) < 1 by decide)
  rw [linearizedConstraintPairing_eq_fderiv_constraint] at he
  change fderiv ℝ con 0 p = 0 at he
  have h : inner ℝ (gradient con 0) p = 0 := by simpa using he
  simpa [dot, grad_con, tangentC] using h

theorem hess_tangent (p : X) : hessianAt problem.objective 0 p 1 = 6*p 1 := by
  have ha := line_d 0 p
  have hq := component ha 0
  have hy := component ha 1
  have hr : r (line 0 p 0 0) (line 0 p 0 1) = 0 := by simp [r]
  have hl := dLateral hq hy hr
  have hc := dTangentC hq hy (by simp) (by simp)
  have hd := hess_component smooth 0 p 1
  simp only [grad_obj, grad_cost, grad_con, PiLp.add_apply] at hd
  apply hd.unique
  simpa [ht, b] using! hl.fun_add hc

theorem second_order :
    problem.toStandardPenaltyProblem.SecondOrderSufficientCondition 0 0 := by
  refine ⟨kkt, smooth.contDiffAt.of_le (by norm_num),
    fun _ => smooth_con.contDiffAt.of_le (by norm_num), ?_⟩
  intro p hp hne
  have hz := tangency hp
  have hn : p 1 ≠ 0 := by
    intro h
    apply hne
    ext i
    fin_cases i
    · exact hz
    · exact h
  let P := problem.toStandardPenaltyProblem
  have he : P.toConstrainedOptimizationProblem.euclideanLagrangian (0 : V).ofLp =
      problem.objective := by
    rw [P.euclideanLagrangian_eq_lagrangian]
    funext x
    simp [StandardPenaltyProblem.lagrangian_eq, P,
      EqualityConstrainedProblem.toStandardPenaltyProblem]
  rw [StandardPenaltyProblem.lagrangianHessianQuadratic_eq,
    ConstrainedOptimizationProblem.lagrangianHessianQuadratic_eq,
    ConstrainedOptimizationProblem.lagrangianHessianAt, he]
  change 0 < inner ℝ p (hessianAt problem.objective 0 p)
  rw [dot, hz, hess_tangent]
  nlinarith [sq_pos_of_ne_zero hn]

end LagrangeNewtonExample
