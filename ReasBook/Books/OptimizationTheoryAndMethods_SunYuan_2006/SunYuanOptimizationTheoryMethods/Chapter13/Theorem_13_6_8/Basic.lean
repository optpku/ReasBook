/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1
import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_6_5.Run
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4.StageQuantities
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_3
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.ActualAlgorithm
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.PenaltyDescent
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Termination

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- The fixed equality-constrained problem `(13.4.1)`-`(13.4.2)` attached to a Powell-Yuan run:
the objective is the supplied source function `f`, and the constraint family is the fixed
residual map `c = method.constraintResidualAt`. -/
def constrainedOptimizationProblem
    (method : @PowellYuanTrustRegionMethod m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ) :
    ConstrainedOptimizationProblem n m Set.univ (∅ : Set (Fin m)) where
  objective := fun x ↦ objective (WithLp.toLp 2 x)
  constraint := fun i x ↦ method.constraintResidualAt (WithLp.toLp 2 x) i
  eqIndices_union_ineqIndices := by
    ext i
    simp
  eqIndices_disjoint_ineqIndices := by
    rw [Set.disjoint_iff]
    simp

/-- Evaluating the fixed constrained problem attached to `method` at `x.ofLp` recovers the source
objective value `objective x`. -/
@[simp] theorem constrainedOptimizationProblem_objective_apply
    (method : @PowellYuanTrustRegionMethod m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (method.constrainedOptimizationProblem objective).objective x.ofLp = objective x := by
  simp [PowellYuanTrustRegionMethod.constrainedOptimizationProblem]

/-- The stationary/KKT points of the fixed problem `(13.4.1)`-`(13.4.2)` attached to a
Powell-Yuan run and source objective `f`. -/
def stationaryPoints
    (method : @PowellYuanTrustRegionMethod m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | ∃ lamStar : Fin m → ℝ,
      (method.constrainedOptimizationProblem objective).IsKKTPoint xStar.ofLp lamStar}

/-- Membership in `method.stationaryPoints objective` is exactly the existence of a KKT
multiplier for the fixed constrained problem `(13.4.1)`-`(13.4.2)`. -/
theorem mem_stationaryPoints_iff
    (method : @PowellYuanTrustRegionMethod m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    xStar ∈ method.stationaryPoints objective ↔
      ∃ lamStar : Fin m → ℝ,
        (method.constrainedOptimizationProblem objective).IsKKTPoint xStar.ofLp lamStar :=
  Iff.rfl

/-- Source-faithful Step-2-removed owner for Theorem 13.6.8: removing the Step-2 convergence test
from an actual Algorithm 13.6.1 run means that every book index `k ≥ 1` with nonzero direction
`d_k` remains active. -/
structure NoStep2Run extends @ActualAlgorithmRun m n where
  tolerance_zero : tolerance = 0
  nonzero_direction_not_terminated :
    ∀ k : ℕ, 1 ≤ k → direction k ≠ 0 →
      ¬ toActualAlgorithmRun.terminatedAt k

/-- Smart constructor for the source-faithful Step-2-removed owner used by Theorem 13.6.8. -/
def toNoStep2Run
    (method : @_root_.PowellYuanTrustRegionMethod m n)
    (hDirectionZeroTerminated :
      ∀ k : ℕ, 1 ≤ k → method.direction k = 0 → method.terminatedAt k)
    (hTolerance : method.tolerance = 0)
    (hMultiplier : ∀ k, 1 ≤ k →
      method.multiplier k = (method.constraintJacobian k)⁺.toEuclideanLin (method.gradient k))
    (hProjectedDirection : ∀ k, 1 ≤ k →
      method.projectedDirection k =
        (method.projectedGradientProjectorAt k).toEuclideanLin (method.direction k))
    (hNonzeroDirectionNotTerminated :
      ∀ k : ℕ, 1 ≤ k → method.direction k ≠ 0 → ¬ method.terminatedAt k) :
    @NoStep2Run m n where
  toActualAlgorithmRun := method.toActualAlgorithmRun
    hMultiplier
    hProjectedDirection
    hDirectionZeroTerminated
  tolerance_zero := hTolerance
  nonzero_direction_not_terminated := hNonzeroDirectionNotTerminated

/-- Helper for Chapter13 Theorem 13.6.8: the source residual
`method.projectedGradientResidualAt k` is nonnegative at every stage. -/
theorem projectedGradientResidual_nonneg
    (method : @PowellYuanTrustRegionMethod m n) (k : ℕ) :
    0 ≤ method.projectedGradientResidualAt k := by
  -- Unfold the source residual once and use norm nonnegativity on both terms.
  rw [PowellYuanTrustRegionMethod.projectedGradientResidualAt_eq]
  positivity

/-- Helper for Chapter13 Theorem 13.6.8: a uniform upper bound on the shifted source residual
sequence provides the `Filter.IsCoboundedUnder` side condition required by the real-valued
`Filter.liminf` API. -/
theorem projectedGradientResidual_isCoboundedUnder_of_uniformBound
    (method : @PowellYuanTrustRegionMethod m n)
    {G : ℝ}
    (hG : ∀ k : ℕ, method.projectedGradientResidualAt (k + 1) ≤ G) :
    Filter.atTop.IsCoboundedUnder
      (· ≥ ·)
      (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)) := by
  -- A pointwise upper bound is exactly the eventual upper bound needed by `Filter.liminf`.
  exact Filter.isCoboundedUnder_ge_of_le Filter.atTop hG


end PowellYuanTrustRegionMethod

end
