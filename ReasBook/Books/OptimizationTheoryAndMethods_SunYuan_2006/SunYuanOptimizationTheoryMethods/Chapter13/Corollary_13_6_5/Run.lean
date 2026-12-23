/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1

noncomputable section

open scoped Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- Quantitative context for Corollary 13.6.5: besides the standing
Assumption 13.6.2, the source proof invokes the Section 13.3 branch witness, a uniform bound on
the trust-region radii, the separate book-index bound `sup_k ‖A_k⁺‖ < ∞` used in `(13.6.39)`,
nonnegativity of the incoming penalty parameters, the multiplier and projected-direction
identifications that connect the recorded method quantities to the canonical owners from
Lemma 13.6.4, and the global multiplier-variation / `‖A_k⁺‖ * ‖B_k‖` bounds used in that lemma.
This package is bundled on the stronger source-faithful corollary run owner below, because
Assumption 13.6.2 alone does not supply the source proof regime for `(13.6.39)`-`(13.6.42)`. -/
def HasCorollary1365Context
    (method : @_root_.PowellYuanTrustRegionMethod m n) : Prop :=
  (∃ radiusBound : ℝ, ∀ k : ℕ, 1 ≤ k → method.radius k ≤ radiusBound) ∧
    (∃ pseudoinverseBound : ℝ,
      ∀ k : ℕ, 1 ≤ k →
        ‖Matrix.pseudoinverse (method.constraintJacobian k)‖ ≤ pseudoinverseBound) ∧
    ∃ b2 : ℝ,
      0 ≤ b2 ∧
        (∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
          powellYuanSection13325
            (method.constraintResidual k)
            (method.constraintJacobian k)
            (method.radius k)
            (method.constraintBound k)
            b2) ∧
        (∀ k : ℕ, 1 ≤ k → 0 ≤ method.sigmaCandidate k) ∧
        (∀ k : ℕ, 1 ≤ k →
          method.multiplier k =
            powellYuanStageMultiplier
              (method.gradient k)
              (method.hessianApproximation k)
              (method.constraintJacobian k)
              (method.direction k)) ∧
        (∀ k : ℕ, 1 ≤ k →
          method.projectedDirection k =
            powellYuanHatDirection
              (powellYuanProjector (method.constraintJacobian k))
              (method.direction k)) ∧
        powellYuanMultiplierVariationBound
          method.multiplier
          method.trialMultiplier
          method.direction ∧
        powellYuanUniformProductBound
          method.constraintJacobian
          method.hessianApproximation

/-- Source-faithful Step-3 owner for Corollary 13.6.5: the textbook corollary is stated in
terms of the recorded Step-3 quantities `Pred_k`, `σ_k`, `d_k`, `A_k`, `c_k`, and `Δ_k`
under the standing Assumption 13.6.2. The raw method owner does not determine the recorded
`Pred_k`, because its fields `multiplier`, `trialMultiplier`, and `projectedDirection` are not
constrained by the source Step-3 identities. This owner keeps only that standing assumption and
the intrinsic Step-3 semantics needed to interpret the book quantities. -/
structure PredictedReductionRun extends @_root_.PowellYuanTrustRegionMethod m n where
  tolerance_pos : 0 < tolerance
  assumption1362 : toPowellYuanTrustRegionMethod.satisfiesAssumption1362
  multiplier_eq_stageMultiplier :
    ∀ k : ℕ, 1 ≤ k →
      multiplier k =
        powellYuanStageMultiplier
          (gradient k)
          (hessianApproximation k)
          (constraintJacobian k)
          (direction k)
  projectedDirection_eq_hatDirection :
    ∀ k : ℕ, 1 ≤ k →
      projectedDirection k =
        powellYuanHatDirection
          (powellYuanProjector (constraintJacobian k))
          (direction k)

/-- Smart constructor for the source-faithful Step-3 owner used by Corollary 13.6.5. -/
def toPredictedReductionRun
    (method : @_root_.PowellYuanTrustRegionMethod m n)
    (hTolerance : 0 < method.tolerance)
    (h1362 : method.satisfiesAssumption1362)
    (hMultiplier :
      ∀ k : ℕ, 1 ≤ k →
        method.multiplier k =
          powellYuanStageMultiplier
            (method.gradient k)
            (method.hessianApproximation k)
            (method.constraintJacobian k)
            (method.direction k))
    (hProjectedDirection :
      ∀ k : ℕ, 1 ≤ k →
        method.projectedDirection k =
          powellYuanHatDirection
            (powellYuanProjector (method.constraintJacobian k))
            (method.direction k)) :
    @PredictedReductionRun m n where
  toPowellYuanTrustRegionMethod := method
  -- The lower-bound constants of 13.6.5 require a positive tolerance.
  tolerance_pos := hTolerance
  assumption1362 := h1362
  multiplier_eq_stageMultiplier := hMultiplier
  projectedDirection_eq_hatDirection := hProjectedDirection

/-- Source-faithful corollary owner for Chapter13 Corollary 13.6.5: relative to the public
Step-3 owner `PredictedReductionRun`, the source proof also uses the quantitative context from
`(13.6.34)`-`(13.6.42)`, including the separate pseudoinverse bound used in `(13.6.39)` and the
trial-multiplier control entering `Pred_k`. This owner packages that heavier proof route for
downstream bridges while the public labeled theorem stays on the lighter Step-3 owner. -/
structure Corollary1365Run extends @PredictedReductionRun m n where
  lowerBoundContext : HasCorollary1365Context toPredictedReductionRun.toPowellYuanTrustRegionMethod

/-- Smart constructor for the source-faithful corollary owner of Corollary 13.6.5. -/
def toCorollary1365Run
    (method : @_root_.PowellYuanTrustRegionMethod m n)
    (hMultiplier :
      ∀ k : ℕ, 1 ≤ k →
        method.multiplier k =
          powellYuanStageMultiplier
            (method.gradient k)
            (method.hessianApproximation k)
            (method.constraintJacobian k)
            (method.direction k))
    (hProjectedDirection :
      ∀ k : ℕ, 1 ≤ k →
        method.projectedDirection k =
          powellYuanHatDirection
            (powellYuanProjector (method.constraintJacobian k))
            (method.direction k))
    (hTolerance : 0 < method.tolerance)
    (h1362 : method.satisfiesAssumption1362)
    (hLowerBoundContext : HasCorollary1365Context method) :
    @Corollary1365Run m n where
  toPredictedReductionRun := method.toPredictedReductionRun hTolerance h1362 hMultiplier hProjectedDirection
  lowerBoundContext := hLowerBoundContext

end PowellYuanTrustRegionMethod

end
