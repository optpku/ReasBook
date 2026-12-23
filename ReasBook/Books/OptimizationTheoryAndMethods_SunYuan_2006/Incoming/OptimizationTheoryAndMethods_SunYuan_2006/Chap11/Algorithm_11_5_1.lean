/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_5_2
import ReasLib.Optimization.EqualityConstrained.LinearProjectedGradient

open EqualityConstrained

/- The feasible set `Aᵀ x = b` is shared with Algorithm 11.5.2. The null-space maps
`NullSpace.reducedGradient` and `NullSpace.direction` give the direction `-Z (Zᵀ ∇f(x_k))`.
The run records its stages explicitly. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_5_1.lean
Chapter11 Algorithm 11.5.1: the null-space projected-gradient method for the linearly
constrained problem `Aᵀ x = b` starts from a feasible point `x₁`, fixes a matrix `Z` satisfying
`Aᵀ Z = 0` and `rank Z = n - m` under the dimension side condition `m ≤ n`, assumes that
the objective has the genuine gradient `∇f(x_k)` at each stage `k ≥ 1`, sets
`d_k = -Z Zᵀ ∇f(x_k)`, stops exactly when `‖d_k‖ ≤ ε`, and otherwise updates
`x_(k + 1) = x_k + α_k • d_k` with a positive line-search step size `α_k`.
-/
#check (@_root_.EqualityConstrained.LinearProjectedGradient.Run.mk :
  ∀ {n m : ℕ}
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (constraintMatrix : Matrix (Fin n) (Fin m) ℝ)
    (constraintTarget : EuclideanSpace ℝ (Fin m))
    (nullMatrix : Matrix (Fin n) (Fin (n - m)) ℝ)
    (tolerance : ℝ)
    (initialPoint : EuclideanSpace ℝ (Fin n))
    (active : ℕ → Prop)
    (iterate : ℕ → EuclideanSpace ℝ (Fin n))
    (stepSize : ℕ → ℝ),
    m ≤ n →
    0 ≤ tolerance →
    initialPoint ∈ linearlyConstrainedFeasibleSet constraintMatrix constraintTarget →
    (constraintMatrix.transpose * nullMatrix = 0 ∧ Matrix.rank nullMatrix = n - m) →
    iterate 1 = initialPoint →
    (∀ k, 1 ≤ k → HasGradientAt objective (gradient objective (iterate k)) (iterate k)) →
    (∀ k, 1 ≤ k → active k →
      iterate k ∈ linearlyConstrainedFeasibleSet constraintMatrix constraintTarget) →
    (∀ k, 1 ≤ k → (active k ↔
      tolerance < ‖NullSpace.direction nullMatrix
        (NullSpace.reducedGradient nullMatrix (gradient objective (iterate k)))‖)) →
    (∀ k, 1 ≤ k → active k → 0 < stepSize k) →
    (∀ k, 1 ≤ k → active k →
      iterate (k + 1) = iterate k + stepSize k • NullSpace.direction nullMatrix
        (NullSpace.reducedGradient nullMatrix (gradient objective (iterate k)))) →
    LinearProjectedGradient.Run n m)

#check (@LinearProjectedGradient.Run.toIterates :
  ∀ {n m : ℕ}, LinearProjectedGradient.Run n m → ℕ → EuclideanSpace ℝ (Fin n))

#check (@LinearProjectedGradient.Run.toIterates_apply :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m) (k : ℕ),
    method.toIterates k = method.iterate k)

#check (@LinearProjectedGradient.Run.directionAt :
  ∀ {n m : ℕ}, LinearProjectedGradient.Run n m → ℕ → EuclideanSpace ℝ (Fin n))

#check (@LinearProjectedGradient.Run.directionAt_eq :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m) (k : ℕ),
    method.directionAt k = NullSpace.direction method.nullMatrix
      (NullSpace.reducedGradient method.nullMatrix (gradient method.objective (method.iterate k))))

#check (@LinearProjectedGradient.Run.terminatedAt :
  ∀ {n m : ℕ}, LinearProjectedGradient.Run n m → ℕ → Prop)

#check (@LinearProjectedGradient.Run.terminatedAt_iff :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m) (k : ℕ),
    method.terminatedAt k ↔ ‖method.directionAt k‖ ≤ method.tolerance)

#check (@LinearProjectedGradient.Run.initialPoint_mem_feasibleSet :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m),
    method.initialPoint ∈
      linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget)

#check (@LinearProjectedGradient.Run.iterate_one_eq_initialPoint :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m),
    method.iterate 1 = method.initialPoint)

#check (@LinearProjectedGradient.Run.iterate_one_mem_feasibleSet :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m),
    method.iterate 1 ∈
      linearlyConstrainedFeasibleSet method.constraintMatrix method.constraintTarget)

#check (@LinearProjectedGradient.Run.active_iff_not_terminatedAt :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m) {k : ℕ}, 1 ≤ k →
    (method.active k ↔ ¬ method.terminatedAt k))

#check (@LinearProjectedGradient.Run.iterate_succ_eq_add_direction :
  ∀ {n m : ℕ} (method : LinearProjectedGradient.Run n m) {k : ℕ}, 1 ≤ k →
    method.active k → method.iterate (k + 1) =
      method.iterate k + method.stepSize k • method.directionAt k)
