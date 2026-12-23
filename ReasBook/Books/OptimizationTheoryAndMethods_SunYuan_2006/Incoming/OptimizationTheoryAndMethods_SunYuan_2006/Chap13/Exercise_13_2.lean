/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_4_1
import ReasLib.Optimization.Algorithms.TrustRegion.WorkingSet

open ReasLib.Optimization.Constraints
open ReasLib.Optimization.TrustRegion

-- Domain sampling for this exercise:
-- * core/canonical owner: `NullSpaceTrustRegionMethod` from `Algorithm_13_4_1`
-- * inspected companion API there: `nullSpaceReducedGradient`,
--   `NullSpaceTrustRegionMethod.terminatedAt`, and
--   `NullSpaceTrustRegionMethod.nextRadiusConditionAt`
-- * checked nearby Chapter 13 feasible-set owners such as `cauchyScaleSet` in
--   `Definition_13_3_extra_2`
-- The equality-constrained null-space method already has its owner upstream, so this file keeps
-- only the inequality-specific working-set layer.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Exercise_13_2.lean
Chapter13 Exercise 13.2: an inequality-constrained null-space trust-region method extends the
equality-constrained `NullSpaceTrustRegionMethod` of Algorithm 13.4.1 by adding a fixed
inequality residual map and inequality Jacobian map for the constrained problem, the stagewise
evaluations of those maps along the iterate sequence, feasible inequality residuals at the
iterates, and working sets whose recorded indices are active inequalities. It requires
`nullSpaceBasis k` to parametrize the null space of the combined equality and active-inequality
linearization while `trialStep k` stays in the mixed trust-region feasible set.
-/
#check (_root_.ReasLib.Optimization.TrustRegion.InequalityConstrainedNullSpaceTrustRegionMethod :
  ℕ → ℕ → ℕ → ℕ → Type)

/- The linearized equality and inequality residuals `c_eq + A_eqᵀ d` and `c_ineq + A_ineqᵀ d`
are instances of the same affine residual. -/
#check (linearizedResidual :
  ∀ {m n : ℕ}, EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin m) ℝ →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

#check (linearizedResidual_eq :
  ∀ {m n : ℕ} (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)),
    linearizedResidual c A d = c + Matrix.toEuclideanLin A.transpose d)

#check (InWorkingLinearizedNullSpace :
  ∀ {n mEq mIneq : ℕ}, Matrix (Fin n) (Fin mEq) ℝ → Matrix (Fin n) (Fin mIneq) ℝ →
    Set (Fin mIneq) → EuclideanSpace ℝ (Fin n) → Prop)

#check (inWorkingLinearizedNullSpace_iff :
  ∀ {n mEq mIneq : ℕ} (AEq : Matrix (Fin n) (Fin mEq) ℝ)
    (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)),
    InWorkingLinearizedNullSpace AEq AIneq workingSet d ↔
      Matrix.toEuclideanLin AEq.transpose d = 0 ∧
        ∀ i : Fin mIneq, i ∈ workingSet → Matrix.toEuclideanLin AIneq.transpose d i = 0)

#check (WorkingSetLinearizedFeasible :
  ∀ {n mIneq : ℕ}, EuclideanSpace ℝ (Fin mIneq) → Matrix (Fin n) (Fin mIneq) ℝ →
    Set (Fin mIneq) → EuclideanSpace ℝ (Fin n) → Prop)

#check (workingSetLinearizedFeasible_iff :
  ∀ {n mIneq : ℕ} (cIneq : EuclideanSpace ℝ (Fin mIneq))
    (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)),
    WorkingSetLinearizedFeasible cIneq AIneq workingSet d ↔
      (∀ i : Fin mIneq, i ∈ workingSet → linearizedResidual cIneq AIneq d i = 0) ∧
        ∀ i : Fin mIneq, i ∉ workingSet → 0 ≤ linearizedResidual cIneq AIneq d i)

#check (mixedLinearizedFeasibleSet :
  ∀ {n mEq mIneq : ℕ}, ℝ →
    EuclideanSpace ℝ (Fin mEq) → Matrix (Fin n) (Fin mEq) ℝ →
    EuclideanSpace ℝ (Fin mIneq) → Matrix (Fin n) (Fin mIneq) ℝ →
    Set (Fin mIneq) → Set (EuclideanSpace ℝ (Fin n)))

#check (mem_mixedLinearizedFeasibleSet_iff :
  ∀ {n mEq mIneq : ℕ} (Δ : ℝ)
    (cEq : EuclideanSpace ℝ (Fin mEq)) (AEq : Matrix (Fin n) (Fin mEq) ℝ)
    (cIneq : EuclideanSpace ℝ (Fin mIneq)) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)),
    d ∈ mixedLinearizedFeasibleSet Δ cEq AEq cIneq AIneq workingSet ↔
      ‖d‖ ≤ Δ ∧ linearizedResidual cEq AEq d = 0 ∧
        WorkingSetLinearizedFeasible cIneq AIneq workingSet d)

#check (InequalityConstrainedNullSpaceTrustRegionMethod.toNullSpaceTrustRegionMethod :
  ∀ {n mEq mIneq t : ℕ}, InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t →
    _root_.NullSpaceTrustRegionMethod n mEq t)

#check (InequalityConstrainedNullSpaceTrustRegionMethod.iterateSequence :
  ∀ {n mEq mIneq t : ℕ}, InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t →
    ℕ → EuclideanSpace ℝ (Fin n))

#check (InequalityConstrainedNullSpaceTrustRegionMethod.iterateSequence_apply :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
    method.iterateSequence k = method.iterate k)

#check
  (InequalityConstrainedNullSpaceTrustRegionMethod.inequalityResidual_eq_inequalityResidualAt_iterate :
    ∀ {n mEq mIneq t : ℕ}
      (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
      1 ≤ k → method.inequalityResidual k = method.inequalityResidualAt (method.iterate k))

#check
  (InequalityConstrainedNullSpaceTrustRegionMethod.inequalityJacobian_eq_inequalityJacobianAt_iterate :
    ∀ {n mEq mIneq t : ℕ}
      (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
      1 ≤ k → method.inequalityJacobian k = method.inequalityJacobianAt (method.iterate k))

#check (InequalityConstrainedNullSpaceTrustRegionMethod.inequalityResidual_nonneg :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
    1 ≤ k → ∀ i : Fin mIneq, 0 ≤ method.inequalityResidual k i)

#check (InequalityConstrainedNullSpaceTrustRegionMethod.workingSet_mem_inequalityResidual_eq_zero :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
    1 ≤ k → ∀ i : Fin mIneq, i ∈ method.workingSet k → method.inequalityResidual k i = 0)

#check (InequalityConstrainedNullSpaceTrustRegionMethod.feasibleSetAt :
  ∀ {n mEq mIneq t : ℕ}, InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t →
    ℕ → Set (EuclideanSpace ℝ (Fin n)))

#check (InequalityConstrainedNullSpaceTrustRegionMethod.workingLinearizedNullSpaceAt :
  ∀ {n mEq mIneq t : ℕ}, InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t →
    ℕ → Set (EuclideanSpace ℝ (Fin n)))

#check (InequalityConstrainedNullSpaceTrustRegionMethod.mem_workingLinearizedNullSpaceAt_iff :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ) (d : EuclideanSpace ℝ (Fin n)),
    d ∈ method.workingLinearizedNullSpaceAt k ↔
      InWorkingLinearizedNullSpace
        (method.constraintJacobian k) (method.inequalityJacobian k) (method.workingSet k) d)

#check (InequalityConstrainedNullSpaceTrustRegionMethod.mem_workingLinearizedNullSpaceAt_iff_exists :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ), 1 ≤ k → ∀ d : EuclideanSpace ℝ (Fin n),
    d ∈ method.workingLinearizedNullSpaceAt k ↔
      ∃ p : EuclideanSpace ℝ (Fin t), d = Matrix.toEuclideanLin (method.nullSpaceBasis k) p)

#check (InequalityConstrainedNullSpaceTrustRegionMethod.feasibleSetAt_eq :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
    method.feasibleSetAt k =
      mixedLinearizedFeasibleSet (method.radius k)
        (method.constraintResidual k) (method.constraintJacobian k)
        (method.inequalityResidual k) (method.inequalityJacobian k) (method.workingSet k))

#check (InequalityConstrainedNullSpaceTrustRegionMethod.trialStep_mem_feasibleSetAt :
  ∀ {n mEq mIneq t : ℕ}
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ),
    1 ≤ k → method.trialStep k ∈ method.feasibleSetAt k)
