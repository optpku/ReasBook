/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ReasLib.Optimization.Constraints.ExactPenaltyStationarity

open ReasLib.Optimization.Constraints

section

variable {n m : ℕ}

/- The Chapter 10 objective `StandardPenaltyProblem.nonsmoothExactPenalty` is available through
`Definition_10_6_extra_1`. In (10.6.57), the derivative-data subgradient set is represented as the
objective gradient plus the penalty weight times the transposed signed-violation derivative
applied to the Euclidean subgradients of `h` at zero. The transpose is
`ContinuousLinearMap.adjoint`, and the subgradient condition is the global affine-support
inequality `h y ≥ h 0 + inner ℝ v y` for every `y`. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Theorem_10_6_8.lean
Chapter10 Theorem 10.6.8. Here `T` is the greatest norm of a Euclidean subgradient of `h` at
zero. The strict threshold rules out pointwise stationarity for the exact-penalty objective
`problem.nonsmoothExactPenalty h σ` in the sense of (10.6.57). The pointwise obstruction needs
no local-minimizer premise, and the strict inequality already forces the gradient to be nonzero. -/
#check (_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.not_isPenaltyStationaryAt_of_mul_norm_lt :
  ∀ (problem : StandardPenaltyProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (σ T : ℝ) (xStar : EuclideanSpace ℝ (Fin n)),
    IsGreatest (subgradientNormsAtZero h) T →
    0 ≤ σ →
    σ * ‖fderiv ℝ (c⁽-⁾[problem]) xStar‖ < ‖gradient problem.objective xStar‖ / T →
    ¬ problem.IsPenaltyStationaryAt h σ xStar)

#check (_root_.subgradientNormsAtZero : (EuclideanSpace ℝ (Fin m) → ℝ) → Set ℝ)

#check (_root_.mem_subgradientNormsAtZero_iff :
  ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ) (t : ℝ),
    t ∈ subgradientNormsAtZero h ↔
      ∃ v : EuclideanSpace ℝ (Fin m), (∀ y, h y ≥ h 0 + inner ℝ v y) ∧ ‖v‖ = t)

#check (_root_.ReasLib.Optimization.Constraints.penaltyStationaritySubgradient :
  (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →
    Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.ReasLib.Optimization.Constraints.IsPenaltyStationary :
  (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) → Prop)

#check (_root_.ReasLib.Optimization.Constraints.mem_penaltyStationaritySubgradient_iff :
  ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ) (g : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (objectiveGradient : EuclideanSpace ℝ (Fin n))
    (constraintViolationDeriv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
    g ∈ penaltyStationaritySubgradient h σ objectiveGradient constraintViolationDeriv ↔
      ∃ v : EuclideanSpace ℝ (Fin m), (∀ y, h y ≥ h 0 + inner ℝ v y) ∧
        g = objectiveGradient + σ • (constraintViolationDeriv.adjoint v))

#check (_root_.ReasLib.Optimization.Constraints.isPenaltyStationary_iff :
  ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ) (σ : ℝ)
    (objectiveGradient : EuclideanSpace ℝ (Fin n))
    (constraintViolationDeriv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
    IsPenaltyStationary h σ objectiveGradient constraintViolationDeriv ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        penaltyStationaritySubgradient h σ objectiveGradient constraintViolationDeriv)

#check (_root_.ReasLib.Optimization.Constraints.norm_gradient_le_of_isPenaltyStationary :
  ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ) (σ T : ℝ)
    (objectiveGradient : EuclideanSpace ℝ (Fin n))
    (constraintViolationDeriv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
    IsPenaltyStationary h σ objectiveGradient constraintViolationDeriv →
    IsGreatest (subgradientNormsAtZero h) T →
    0 ≤ σ →
    ‖objectiveGradient‖ ≤ σ * ‖constraintViolationDeriv‖ * T)

#check (_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.IsPenaltyStationaryAt :
  StandardPenaltyProblem n m → (EuclideanSpace ℝ (Fin m) → ℝ) → ℝ →
    EuclideanSpace ℝ (Fin n) → Prop)

#check (_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.isPenaltyStationaryAt_iff :
  ∀ (problem : StandardPenaltyProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (σ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)),
    problem.IsPenaltyStationaryAt h σ xStar ↔
      IsPenaltyStationary h σ
        (gradient problem.objective xStar) (fderiv ℝ (c⁽-⁾[problem]) xStar))

#check (_root_.ReasLib.Optimization.Constraints.not_isPenaltyStationary_of_mul_norm_lt :
  ∀ (h : EuclideanSpace ℝ (Fin m) → ℝ) (σ T : ℝ)
    (objectiveGradient : EuclideanSpace ℝ (Fin n))
    (constraintViolationDeriv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)),
    IsGreatest (subgradientNormsAtZero h) T →
    0 ≤ σ →
    0 < T →
    σ * ‖constraintViolationDeriv‖ < ‖objectiveGradient‖ / T →
    ¬ IsPenaltyStationary h σ objectiveGradient constraintViolationDeriv)

end
