/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_3
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_3_4
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_1
import Mathlib.Order.Filter.Basic

noncomputable section

open Filter

section Chapter09Theorem912

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace QuadraticProgram

/-- Chapter09 Theorem 9.1.2: if `xStar` is a Chapter 8 KKT point of
`P.toConstrainedOptimizationProblem` with multiplier vector `λ*`, then positivity of `dᵀ G d`
on the Chapter 8 null-constraint directions implies that `xStar` is a strict local minimizer of
`P.objective` on `P.feasibleSet`. -/
theorem isStrictLocalMinOn_of_isKKTPoint_of_positive_on_linearizedNullConstraintDirections
    (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ)
    (hKKT :
      P.toConstrainedOptimizationProblem.IsKKTPoint
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar)
    (hPositive :
      ∀ d : Point,
        (EuclideanSpace.equiv (Fin n) ℝ d) ∈
          P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
            ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar →
          0 < inner ℝ d (Matrix.toEuclideanLin P.G d)) :
    IsStrictLocalMinOn P.objective P.feasibleSet xStar := by
  let e : Point ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  -- First rewrite the source quadratic-form positivity into the Chapter 8 Hessian shape.
  have hPositiveBridge :
      ∀ u ∈
          P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
            (e xStar) lamStar,
        0 <
          P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
            (e xStar) lamStar u := by
    intro u hu
    have hu' :
        e (e.symm u) ∈
          P.toConstrainedOptimizationProblem.linearizedNullConstraintDirections
            (e xStar) lamStar := by
      simpa using hu
    have hQuadratic :
        P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
            (e xStar) lamStar u =
          inner ℝ (e.symm u) (Matrix.toEuclideanLin P.G (e.symm u)) := by
      calc
        P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
            (e xStar) lamStar u =
            P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
              (e xStar) lamStar (e (e.symm u)) := by
                rw [e.apply_symm_apply]
        _ = inner ℝ (e.symm u) (Matrix.toEuclideanLin P.G (e.symm u)) :=
          P.toConstrainedOptimizationProblem_lagrangianHessianQuadratic_eq
            xStar lamStar (e.symm u)
    -- Evaluate the source positivity on the pulled-back direction `e.symm u`.
    exact hQuadratic.symm ▸ hPositive (e.symm u) hu'
  -- Apply the Chapter 8 sufficient-condition theorem to the transported problem.
  have hBridgeStrict :
      IsStrictLocalMinOn
        P.toConstrainedOptimizationProblem.objective
        P.toConstrainedOptimizationProblem.feasibleSet
        (e xStar) :=
    ConstrainedOptimizationProblem.isStrictLocalMinOn_of_positive_lagrangianHessian_on_linearizedNullConstraintDirections
      P.toConstrainedOptimizationProblem
      (e xStar)
      lamStar
      hKKT
      (P.toConstrainedOptimizationProblem_contDiffAt_objective xStar)
      (P.toConstrainedOptimizationProblem_contDiffAt_constraint xStar)
      hPositiveBridge
  refine ⟨?_, ?_⟩
  · -- Feasibility transports directly through the Chapter 9 bridge.
    exact (P.mem_toConstrainedOptimizationProblem_iff xStar).1 hBridgeStrict.mem
  · -- Transport the strict neighborhood comparison back through the coordinate equivalence.
    have hImage :
        e '' (P.feasibleSet \ {xStar}) =
          P.toConstrainedOptimizationProblem.feasibleSet \ {e xStar} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with ⟨hxFeasible, hxNe⟩
        refine ⟨?_, ?_⟩
        · exact (P.mem_toConstrainedOptimizationProblem_iff x).2 hxFeasible
        · intro hEq
          exact hxNe (e.injective hEq)
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        refine ⟨?_, ?_⟩
        · have hyFeasible : e (e.symm y) ∈ P.toConstrainedOptimizationProblem := by
            rw [e.apply_symm_apply]
            exact hy.1
          exact (P.mem_toConstrainedOptimizationProblem_iff (e.symm y)).1 hyFeasible
        · intro hEq
          have hEq' : e xStar = y := by
            calc
              e xStar = e (e.symm y) := by rw [hEq]
              _ = y := e.apply_symm_apply y
          exact hy.2 hEq'.symm
    have hEmbedding := e.toHomeomorph.isEmbedding
    have hMap :
        Filter.map e (nhdsWithin xStar (P.feasibleSet \ {xStar})) =
          nhdsWithin (e xStar) (e '' (P.feasibleSet \ {xStar})) :=
      hEmbedding.map_nhdsWithin_eq _ _
    have hEventuallyBridge :
        {y : Fin n → ℝ |
            P.toConstrainedOptimizationProblem.objective (e xStar) <
              P.toConstrainedOptimizationProblem.objective y} ∈
          Filter.map e (nhdsWithin xStar (P.feasibleSet \ {xStar})) := by
      rw [hMap, hImage]
      exact hBridgeStrict.eventually_lt
    -- Reinterpret the mapped strict comparison as the original objective inequality on `Point`.
    change
      e ⁻¹'
          {y : Fin n → ℝ |
            P.toConstrainedOptimizationProblem.objective (e xStar) <
              P.toConstrainedOptimizationProblem.objective y} ∈
        nhdsWithin xStar (P.feasibleSet \ {xStar})
    simpa [e, P.objectiveTransport_eq, P.objective_eq] using hEventuallyBridge

end QuadraticProgram

end Chapter09Theorem912
