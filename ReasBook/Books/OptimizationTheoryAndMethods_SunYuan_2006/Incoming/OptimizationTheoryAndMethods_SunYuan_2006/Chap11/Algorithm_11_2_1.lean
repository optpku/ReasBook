/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1
import ReasLib.Optimization.EqualityConstrained.VariableElimination

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_2_1.lean
The variable elimination method solves the equality constraints along the graph
`x_B = φ x_N` and pulls the feasible set and objective back to the nonbasic block.
Step 2 uses the transposed Jacobian blocks, the multiplier equation (11.2.12),
and the reduced-gradient residual (11.2.11). Step 3 stops when the reduced
gradient norm is at most the tolerance and otherwise supplies a feasible descent
direction at a continuing stage. Step 4 takes an exact reduced-space line-search
step (11.2.17) and lifts the new nonbasic point to the elimination graph.
-/
#check (_root_.VariableEliminationMethod : ∀ {_basicDim _nonbasicDim : ℕ}, Type)

#check (_root_.EqualityConstrained.VariableElimination.linearizationSpec_iff :
  ∀ {basicDim nonbasicDim : ℕ}
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (constraint : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) →
      EuclideanSpace ℝ (Fin basicDim))
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : EuclideanSpace ℝ (Fin basicDim)) (gTilde : EuclideanSpace ℝ (Fin nonbasicDim)),
    EqualityConstrained.VariableElimination.linearizationSpec objective constraint x AB AN lam
        gTilde ↔
      AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
      AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
      partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
        Matrix.toEuclideanLin AB lam ∧
      gTilde = partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
        Matrix.toEuclideanLin AN lam)

#check (_root_.EqualityConstrained.VariableElimination.exactLineSearch_iff :
  ∀ {basicDim nonbasicDim : ℕ}
    (objective : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) → ℝ)
    (feasibleSet : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)))
    (φ : EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim))
    (xN dBar : EuclideanSpace ℝ (Fin nonbasicDim)) (α : ℝ),
    LineSearch.IsFeasibleExactStep
        (variableEliminationReducedObjective objective φ)
        (variableEliminationReducedFeasibleSet feasibleSet φ) xN dBar α ↔
      IsFeasibleDirectionAt (variableEliminationReducedFeasibleSet feasibleSet φ) xN dBar ∧
      α ∈ variableEliminationLineSearchDomain feasibleSet φ xN dBar ∧
      IsMinOn (fun a : ℝ ↦ objective (φ (xN + a • dBar), xN + a • dBar))
        (variableEliminationLineSearchDomain feasibleSet φ xN dBar) α)

#check (_root_.variableEliminationUpdate :
  ∀ {basicDim nonbasicDim : ℕ},
    (EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin basicDim)) →
    EuclideanSpace ℝ (Fin nonbasicDim) → EuclideanSpace ℝ (Fin nonbasicDim) → ℝ →
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
