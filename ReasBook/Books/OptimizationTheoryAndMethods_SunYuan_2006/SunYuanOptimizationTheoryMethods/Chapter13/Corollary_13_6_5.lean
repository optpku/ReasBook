/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_6_5.RealProjection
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
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_6_5.Run
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_3
noncomputable section

open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

-- Domain sampling for this repair pass:
-- * primary domain: the Chapter 13 source-facing Corollary 13.6.5 theorem on the
--   source-faithful Step-3 owner `PowellYuanTrustRegionMethod.PredictedReductionRun`
--   together with the explicit quantitative context used in `(13.6.34)`-`(13.6.42)`;
-- * inspected owner declarations:
--   `PowellYuanTrustRegionMethod`,
--   `PowellYuanTrustRegionMethod.satisfiesAssumption1362`,
--   `powellYuanSection13325`,
--   `powellYuanStageMultiplier`,
--   `powellYuanMultiplierVariationBound`,
--   `powellYuanUniformProductBound`,
--   `powellYuanSigmaUpdateDenominator`,
--   `powellYuanPredictedReduction`,
--   and `powellYuanPredictedReductionLowerBound`;
-- * source/core/bridge triage:
--   - source-facing: the Corollary 13.6.5 theorem below on the source-faithful Step-3 owner
--     plus its explicit lower-bound context hypothesis
--   - core/canonical: the method owner and the Step-3 denominator/predicted-reduction owners
--   - bridge/view: the reusable Step-3/corollary run owners now live in the item-local
--     foundation module `Corollary_13_6_5.Run`, while this target keeps only the source-facing
--     corollary theorem and its one-use proof-route bridge.

namespace PowellYuanTrustRegionMethod

/-- Quantitative lower-bound context for the public Corollary 13.6.5 theorem: these are
exactly the extra hypotheses from `(13.6.34)`-`(13.6.42)` not already recorded by the
source-faithful Step-3 owner `PredictedReductionRun`. In particular, the Step-3 identities for
`multiplier` and `projectedDirection` stay on `PredictedReductionRun` rather than being
duplicated in this public context package. -/
def HasCorollary1365LowerBoundContext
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
        powellYuanMultiplierVariationBound
          method.multiplier
          method.trialMultiplier
          method.direction ∧
        powellYuanUniformProductBound
          method.constraintJacobian
          method.hessianApproximation

/-- The stronger source-faithful proof context for Corollary 13.6.5 contains the lighter
quantitative lower-bound package used by the public theorem. -/
theorem HasCorollary1365Context.toLowerBoundContext
    {method : @_root_.PowellYuanTrustRegionMethod m n}
    (hContext : HasCorollary1365Context method) :
    HasCorollary1365LowerBoundContext method := by
  rcases hContext with
    ⟨hRadiusBound, hPseudoinverseBound, b2, hb2_nonneg, hSection13325, hSigmaNonneg,
      hMultiplierEq, hProjectedDirectionEq, hMultiplierVariation, hUniformProduct⟩
  exact ⟨hRadiusBound, hPseudoinverseBound, b2, hb2_nonneg, hSection13325, hSigmaNonneg,
    hMultiplierVariation, hUniformProduct⟩

/-- A source-faithful corollary run carries the lighter lower-bound context needed by the public
Corollary 13.6.5 theorem. -/
theorem Corollary1365Run.toLowerBoundContext
    (method : @Corollary1365Run m n) :
    HasCorollary1365LowerBoundContext method.toPowellYuanTrustRegionMethod :=
  method.lowerBoundContext.toLowerBoundContext

open SunYuanProjection

/-- Helper for Chapter13 Corollary 13.6.5: the Powell-Yuan hat direction is the orthogonal
projection of `d` onto `range(A)`. -/
private lemma hatDirection_eq_rangeProjection
    (A : Matrix (Fin n) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    powellYuanHatDirection (P̄[A]) d =
      A.toEuclideanLin.range.orthogonalProjectionOnto d := by
  -- Normalize `d̂ = d - P̄ d` to the `A A⁺ d` formula and identify it with the range projection.
  rw [powellYuanHatDirection_eq, powellYuanProjector_eq]
  calc
    d - Matrix.toEuclideanLin ((1 : Matrix (Fin n) (Fin n) ℝ) - A * A⁺) d
        = d - (d - Matrix.toEuclideanLin (A * A⁺) d) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = Matrix.toEuclideanLin (A * A⁺) d := by
          abel_nf
    _ = A.toEuclideanLin (Matrix.pseudoinverseMulVec A d) := by
          rw [toEuclideanLin_mul_apply]
          rfl
    _ = A.toEuclideanLin.range.orthogonalProjectionOnto d := by
          simpa using realToEuclideanLin_pseudoinverseMulVec A d

/-- Helper for Chapter13 Corollary 13.6.5: applying the Powell-Yuan projector gives the
orthogonal-complement component of the input vector. -/
private lemma projectedDirection_eq_sub_rangeProjection
    (A : Matrix (Fin n) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (P̄[A]) d =
      d - A.toEuclideanLin.range.orthogonalProjectionOnto d := by
  -- Expand `P̄ = I - A A⁺` and reuse the range-projection formula for `A A⁺ d`.
  rw [powellYuanProjector_eq]
  calc
    Matrix.toEuclideanLin ((1 : Matrix (Fin n) (Fin n) ℝ) - A * A⁺) d
        = d - Matrix.toEuclideanLin (A * A⁺) d := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = d - A.toEuclideanLin (Matrix.pseudoinverseMulVec A d) := by
          rw [toEuclideanLin_mul_apply]
          rfl
    _ = d - A.toEuclideanLin.range.orthogonalProjectionOnto d := by
          rw [realToEuclideanLin_pseudoinverseMulVec]

/-- Helper for Chapter13 Corollary 13.6.5: the normal and tangential Powell-Yuan components sum
back to the original step. -/
private lemma hatDirection_add_projectedDirection
    (A : Matrix (Fin n) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    powellYuanHatDirection (P̄[A]) d + Matrix.toEuclideanLin (P̄[A]) d = d := by
  -- Add the range projection and its orthogonal-complement part.
  rw [hatDirection_eq_rangeProjection, projectedDirection_eq_sub_rangeProjection]
  abel_nf

/-- Helper for Chapter13 Corollary 13.6.5: the hat direction belongs to the range of the stage
Jacobian map. -/
private lemma hatDirection_mem_range
    (A : Matrix (Fin n) (Fin m) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    powellYuanHatDirection (P̄[A]) d ∈ A.toEuclideanLin.range := by
  -- Rewrite to the orthogonal range projection and read off the subtype witness.
  rw [hatDirection_eq_rangeProjection]
  exact (A.toEuclideanLin.range.orthogonalProjectionOnto d).2

/-- Helper for Chapter13 Corollary 13.6.5: applying the Powell-Yuan projector lands in the
orthogonal complement of `range(A)`. -/
private lemma projector_apply_mem_rangeOrthogonal
    (A : Matrix (Fin n) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (P̄[A]) u ∈ A.toEuclideanLin.rangeᗮ := by
  -- Normalize the projected component to `u - proj_range u`.
  rw [projectedDirection_eq_sub_rangeProjection]
  simpa using
    (Submodule.sub_starProjection_mem_orthogonal (K := A.toEuclideanLin.range) u)

/-- Helper for Chapter13 Corollary 13.6.5: the transpose pseudoinverse action is bounded by the
operator norm `‖A⁺‖`. -/
private lemma pseudoinverseTranspose_apply_norm_le
    (A : Matrix (Fin n) (Fin m) ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    ‖(A⁺).transpose.toEuclideanLin c‖ ≤ ‖A⁺‖ * ‖c‖ := by
  -- Apply the operator-norm estimate to `(A⁺)ᵀ` and rewrite its norm once.
  calc
    ‖(A⁺).transpose.toEuclideanLin c‖ ≤ ‖(A⁺).transpose‖ * ‖c‖ := by
      simpa [Matrix.toEuclideanLin_apply] using
        (Matrix.l2_opNorm_mulVec (A := (A⁺).transpose) c)
    _ = ‖A⁺‖ * ‖c‖ := by
      congr 1
      simpa using (Matrix.l2_opNorm_conjTranspose (A := A⁺))

/-- Helper for Chapter13 Corollary 13.6.5: the Powell-Yuan hat direction is the transpose
pseudoinverse image of the residual difference `(c + Aᵀ d) - c`. -/
private lemma hatDirection_eq_pseudoinverseTranspose_constraintResidualDiff
    (A : Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) :
    powellYuanHatDirection (P̄[A]) d =
      (A⁺).transpose.toEuclideanLin (cdtConstraintResidual c A d - c) := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  have hdBar_zero : Matrix.toEuclideanLin A.transpose dBar = 0 := by
    -- The projected tangential component lies in the orthogonal complement of `range(A)`.
    apply orthogonalComplement_eq_zero_under_transpose (A := A)
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  have hHat_image :
      Matrix.toEuclideanLin A.transpose dHat =
        Matrix.toEuclideanLin A.transpose d := by
    -- Insert the vanishing tangential contribution into the transpose image.
    calc
      Matrix.toEuclideanLin A.transpose dHat
          = Matrix.toEuclideanLin A.transpose dHat +
              Matrix.toEuclideanLin A.transpose dBar := by
                rw [hdBar_zero, add_zero]
      _ = Matrix.toEuclideanLin A.transpose (dHat + dBar) := by
            rw [LinearMap.map_add]
      _ = Matrix.toEuclideanLin A.transpose d := by
            rw [hatDirection_add_projectedDirection]
  have hprojectionMap :
      Matrix.toEuclideanLin (A * A⁺) =
        A.toEuclideanLin.range.subtypeL ∘ₗ
          A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap := by
    -- The matrix `A A⁺` acts as the orthogonal projection onto `range(A)`.
    ext u i
    change (Matrix.toEuclideanLin (A * A⁺) u) i =
      (A.toEuclideanLin.range.subtypeL
        (A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap u)) i
    calc
      (Matrix.toEuclideanLin (A * A⁺) u) i
          = (A.toEuclideanLin (Matrix.pseudoinverseMulVec A u)) i := by
              rw [toEuclideanLin_mul_apply]
              rfl
      _ = ((A.toEuclideanLin.range.orthogonalProjectionOnto u : A.toEuclideanLin.range) :
            EuclideanSpace ℝ (Fin n)) i := by
            simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
              (realToEuclideanLin_pseudoinverseMulVec A u)
      _ = (A.toEuclideanLin.range.subtypeL
            (A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap u)) i := by
            rfl
  have hprojectionSelfAdjoint :
      LinearMap.adjoint (Matrix.toEuclideanLin (A * A⁺)) =
        Matrix.toEuclideanLin (A * A⁺) := by
    -- Orthogonal projection onto a closed subspace is self-adjoint.
    let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      A.toEuclideanLin.range.subtypeL ∘ₗ
        A.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap
    have hPadj : P = LinearMap.adjoint P := by
      refine (LinearMap.eq_adjoint_iff P P).2 ?_
      intro x y
      calc
        inner ℝ
            (((A.toEuclideanLin.range.orthogonalProjectionOnto x :
              A.toEuclideanLin.range) : EuclideanSpace ℝ (Fin n)))
            y
            =
          inner ℝ
            (((A.toEuclideanLin.range.orthogonalProjectionOnto x :
              A.toEuclideanLin.range) : EuclideanSpace ℝ (Fin n)))
            (((A.toEuclideanLin.range.orthogonalProjectionOnto y :
              A.toEuclideanLin.range) : EuclideanSpace ℝ (Fin n))) := by
                exact
                  (A.toEuclideanLin.range.inner_orthogonalProjectionOnto_eq_of_mem_left
                    (A.toEuclideanLin.range.orthogonalProjectionOnto x)
                    y).symm
        _ = inner ℝ x
              (((A.toEuclideanLin.range.orthogonalProjectionOnto y :
                A.toEuclideanLin.range) : EuclideanSpace ℝ (Fin n))) := by
              exact
                A.toEuclideanLin.range.inner_orthogonalProjectionOnto_eq_of_mem_right
                  (A.toEuclideanLin.range.orthogonalProjectionOnto y)
                  x
    rw [hprojectionMap, show LinearMap.adjoint P = P by exact hPadj.symm]
  have hAAplus_fix :
      Matrix.toEuclideanLin (A * A⁺) dHat = dHat := by
    -- The range projection fixes vectors that already lie in `range(A)`.
    have hfix :
        A.toEuclideanLin.range.orthogonalProjectionOnto dHat =
          ⟨dHat, hatDirection_mem_range (A := A) (d := d)⟩ := by
      simpa using
        A.toEuclideanLin.range.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨dHat, hatDirection_mem_range (A := A) (d := d)⟩
    calc
      Matrix.toEuclideanLin (A * A⁺) dHat
          = A.toEuclideanLin.range.orthogonalProjectionOnto dHat := by
              rw [hprojectionMap]
              rfl
      _ = dHat := by
            simpa [hfix] using congrArg Subtype.val hfix
  -- Rewrite `d̂` through the self-adjoint range projection `A A⁺`.
  calc
    powellYuanHatDirection (P̄[A]) d
        = (A⁺).transpose.toEuclideanLin (Matrix.toEuclideanLin A.transpose dHat) := by
            dsimp [dHat]
            rw [← toEuclideanLin_mul_apply]
            rw [← Matrix.transpose_mul]
            rw [show Matrix.toEuclideanLin ((A * A⁺).transpose) =
                LinearMap.adjoint (Matrix.toEuclideanLin (A * A⁺)) by
                  simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A * A⁺))]
            rw [hprojectionSelfAdjoint]
            exact hAAplus_fix.symm
    _ = (A⁺).transpose.toEuclideanLin (Matrix.toEuclideanLin A.transpose d) := by
          rw [hHat_image]
    _ = (A⁺).transpose.toEuclideanLin (cdtConstraintResidual c A d - c) := by
          congr 1
          simp [cdtConstraintResidual]

/-- Helper for Chapter13 Corollary 13.6.5: if the linearized residual is no larger than `‖c‖`,
then the source estimate `‖d̂‖ ≤ 2 ‖A⁺‖ ‖c‖` holds. -/
private lemma hatDirectionNorm_le_twoMulPseudoinverseMulConstraintNorm
    (A : Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n))
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    ‖powellYuanHatDirection (P̄[A]) d‖ ≤ 2 * ‖A⁺‖ * ‖c‖ := by
  -- Rewrite `d̂` through the residual difference and apply the operator-norm estimate.
  rw [hatDirection_eq_pseudoinverseTranspose_constraintResidualDiff
    (A := A) (c := c) (d := d)]
  calc
    ‖(A⁺).transpose.toEuclideanLin (cdtConstraintResidual c A d - c)‖
        ≤ ‖A⁺‖ * ‖cdtConstraintResidual c A d - c‖ :=
          pseudoinverseTranspose_apply_norm_le (A := A) (c := cdtConstraintResidual c A d - c)
    _ ≤ ‖A⁺‖ * (‖cdtConstraintResidual c A d‖ + ‖c‖) := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ ‖A⁺‖ * (2 * ‖c‖) := by
          gcongr
          linarith [hres, norm_nonneg c]
    _ = 2 * ‖A⁺‖ * ‖c‖ := by ring

/-- Helper for Chapter13 Corollary 13.6.5: normalizing the recorded candidate reduction once
exposes the canonical Step-3 source formula used by Lemma 13.6.4. -/
private lemma predictedReductionCandidate_eq_sourceFormula
    (method : @PredictedReductionRun m n)
    (k : ℕ) (hk : 1 ≤ k)
    (hNotTerm : ¬ method.terminatedAt k) :
    method.predictedReductionCandidate k =
      powellYuanPredictedReduction
        (method.gradient k)
        (method.hessianApproximation k)
        (method.constraintJacobianAt (method.iterate k))
        (method.constraintResidual k)
        (powellYuanStageMultiplier
          (method.gradient k)
          (method.hessianApproximation k)
          (method.constraintJacobianAt (method.iterate k))
          (method.direction k))
        (method.trialMultiplier k)
        (method.sigmaCandidate k)
        (method.direction k)
        (powellYuanHatDirection
          (powellYuanProjector (method.constraintJacobianAt (method.iterate k)))
          (method.direction k)) := by
  -- Normalize the recorded candidate reduction to the canonical source formula.
  calc
    method.predictedReductionCandidate k
        =
          powellYuanPredictedReduction
            (method.gradient k)
            (method.hessianApproximation k)
            (method.constraintJacobian k)
            (method.constraintResidual k)
            (method.multiplier k)
            (method.trialMultiplier k)
            (method.sigmaCandidate k)
            (method.direction k)
            (method.projectedDirection k) :=
              method.predictedReductionCandidate_spec k hk hNotTerm
    _ =
          powellYuanPredictedReduction
            (method.gradient k)
            (method.hessianApproximation k)
            (method.constraintJacobianAt (method.iterate k))
            (method.constraintResidual k)
            (powellYuanStageMultiplier
              (method.gradient k)
              (method.hessianApproximation k)
              (method.constraintJacobianAt (method.iterate k))
              (method.direction k))
            (method.trialMultiplier k)
            (method.sigmaCandidate k)
            (method.direction k)
            (powellYuanHatDirection
              (powellYuanProjector (method.constraintJacobianAt (method.iterate k)))
              (method.direction k)) := by
                simp [method.constraintJacobian_eq_at hk,
                  method.multiplier_eq_stageMultiplier k hk,
                  method.projectedDirection_eq_hatDirection k hk]

/-- Helper for Chapter13 Corollary 13.6.5: subtracting the stage multiplier from the shifted
gradient produces the projected shifted gradient. -/
private lemma barGradient_sub_stageMultiplier_eq_projectedBarGradient
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ḡ[g, B, A, d] - Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d) =
      P̄ḡ[g, B, A, d] := by
  -- Expand the source owners once and collect the `I - A A⁺` action.
  rw [powellYuanStageMultiplier_eq, powellYuanProjectedBarGradient_eq, powellYuanProjector_eq]
  calc
    ḡ[g, B, A, d] - Matrix.toEuclideanLin A ((A⁺).toEuclideanLin (ḡ[g, B, A, d]))
        = ḡ[g, B, A, d] - Matrix.toEuclideanLin (A * A⁺) (ḡ[g, B, A, d]) := by
            rw [toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin ((1 : Matrix (Fin n) (Fin n) ℝ) - A * A⁺) (ḡ[g, B, A, d]) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Helper for Chapter13 Corollary 13.6.5: the stopping-residual core `g - A λ` can be rewritten
as the projected shifted gradient minus the explicit `B d̂` correction. -/
private lemma projectedResidual_eq_projectedBarGradient_sub_hatCorrection
    (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    g - Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d) =
      P̄ḡ[g, B, A, d] -
        Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d) := by
  -- Route correction: normalize `g - A λ` through the shifted gradient first, then peel off the
  -- `B d̂` term explicitly instead of comparing the two spellings by raw unfolding.
  calc
    g - Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)
        =
          (ḡ[g, B, A, d] -
            Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d)) -
            Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d) := by
              rw [powellYuanBarGradient_eq]
              abel_nf
    _ =
          (ḡ[g, B, A, d] -
            Matrix.toEuclideanLin A (powellYuanStageMultiplier g B A d)) -
            Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d) := by
              abel_nf
    _ = P̄ḡ[g, B, A, d] -
          Matrix.toEuclideanLin B (powellYuanHatDirection (P̄[A]) d) := by
            rw [barGradient_sub_stageMultiplier_eq_projectedBarGradient]

/-- Helper for Chapter13 Corollary 13.6.5: with zero model data, the zero step solves the CDT
subproblem on any nonnegative trust-region radius. -/
private lemma zeroData_isCdtSolution
    (A : Matrix (Fin n) (Fin m) ℝ)
    (Δ : ℝ)
    (hΔ_nonneg : 0 ≤ Δ) :
    IsCdtSolution
      (0 : Matrix (Fin n) (Fin n) ℝ)
      0
      A
      0
      Δ
      0
      0 := by
  -- The zero step is feasible, and the zero quadratic model is constant on the feasible set.
  rw [isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn]
  constructor
  · rw [mem_cdtFeasibleSet_iff]
    simp [cdtConstraintResidual, hΔ_nonneg]
  · intro d hd
    simp [cdtObjective]

/-- Helper for Chapter13 Corollary 13.6.5: the Section 13.3 branch hypothesis and the Step-2
constraint bound force `‖c + Aᵀ d‖ ≤ ‖c‖`. -/
private lemma constraintResidualNorm_le_constraintResidual_of_section13325
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (Δ ξ b2 : ℝ)
    (hb2_nonneg : 0 ≤ b2)
    (hΔ_nonneg : 0 ≤ Δ)
    (hRank : Matrix.rank A = m)
    (hSection : powellYuanSection13325 c A Δ ξ b2)
    (hConstraint : ‖cdtConstraintResidual c A d‖ ≤ ξ) :
    ‖cdtConstraintResidual c A d‖ ≤ ‖c‖ := by
  -- First record that the residual decrease lower bound is nonnegative.
  have hDecrease :
      min ‖c‖ ((b2 * Δ) / ‖A⁺‖) ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖ := by
    simpa [ge_iff_le] using
      powellYuanConstraintResidualDecreaseLowerBound
        (ck := c)
        (Ak := A)
        (dk := d)
        (trustRegionRadius := Δ)
        (ξk := ξ)
        (b2 := b2)
        hb2_nonneg
        hΔ_nonneg
        hRank
        hSection
        hConstraint
  have hmin_nonneg : 0 ≤ min ‖c‖ ((b2 * Δ) / ‖A⁺‖) := by
    refine le_min (norm_nonneg _) ?_
    exact div_nonneg (mul_nonneg hb2_nonneg hΔ_nonneg) (norm_nonneg _)
  have hdiff_nonneg : 0 ≤ ‖c‖ - ‖cdtConstraintResidual c A d‖ :=
    le_trans hmin_nonneg hDecrease
  linarith

/-- Helper for Chapter13 Corollary 13.6.5: if the trial residual is no larger than `‖c‖`, then
the midpoint residual from `(13.6.30)` is also bounded by `‖c‖`. -/
private lemma midpointConstraintResidualNorm_le
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (hres : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖ := by
  -- Rewrite the midpoint residual as the average of the current and trial residuals.
  have hmid :
      (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • cdtConstraintResidual c A d =
        c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d := by
    calc
      (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • cdtConstraintResidual c A d
          = (1 / 2 : ℝ) • c +
              (1 / 2 : ℝ) • (c + Matrix.toEuclideanLin A.transpose d) := by
                rfl
      _ = (1 / 2 : ℝ) • c +
            ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) := by
              rw [smul_add]
      _ = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • c +
            (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d := by
              rw [← add_assoc, ← add_smul]
      _ = c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d := by
            norm_num
  rw [← hmid]
  -- The triangle inequality reduces the midpoint estimate to the assumed residual comparison.
  calc
    ‖(1 / 2 : ℝ) • c + (1 / 2 : ℝ) • cdtConstraintResidual c A d‖
        ≤ ‖(1 / 2 : ℝ) • c‖ + ‖(1 / 2 : ℝ) • cdtConstraintResidual c A d‖ :=
          norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖c‖ + (1 / 2 : ℝ) * ‖cdtConstraintResidual c A d‖ := by
          rw [norm_smul, norm_smul]
          norm_num
    _ ≤ ‖c‖ := by
          nlinarith [hres, norm_nonneg c]

/-- Helper for Chapter13 Corollary 13.6.5: a multiplier-variation bound and the midpoint
residual estimate turn the midpoint inner product into the lower bound
`-(δ₂ ‖d‖ ‖c‖)`. -/
private lemma midpointMultiplierVariationLowerBound
    (delta2 : ℝ)
    (lamTrial lamStage : EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (hLamVariation : ‖lamTrial - lamStage‖ ≤ delta2 * ‖d‖)
    (hResidualNormLe : ‖cdtConstraintResidual c A d‖ ≤ ‖c‖) :
    -(delta2 * ‖d‖ * ‖c‖) ≤
      inner ℝ
        (lamTrial - lamStage)
        (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) := by
  have hMidpointNorm :
      ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤ ‖c‖ := by
    -- Reuse the midpoint-residual estimate to control the inner-product test vector.
    exact midpointConstraintResidualNorm_le (c := c) (A := A) (d := d) hResidualNormLe
  have hProd :
      ‖lamTrial - lamStage‖ *
          ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ ≤
        delta2 * ‖d‖ * ‖c‖ := by
    -- Compare the product of norms against the recorded multiplier variation scale.
    nlinarith [hLamVariation, hMidpointNorm, norm_nonneg (lamTrial - lamStage),
      norm_nonneg (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d),
      norm_nonneg d, norm_nonneg c]
  have hInnerAbs :
      |inner ℝ
          (lamTrial - lamStage)
          (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d)| ≤
        ‖lamTrial - lamStage‖ *
          ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖ := by
    -- This is the standard Cauchy-Schwarz control on the midpoint pairing.
    simpa using
      abs_real_inner_le_norm
        (lamTrial - lamStage)
        (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d)
  have hInnerLower :
      -(‖lamTrial - lamStage‖ *
          ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖) ≤
        inner ℝ
          (lamTrial - lamStage)
          (c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d) := by
    -- Extract the lower half of the absolute-value estimate.
    exact (abs_le.mp hInnerAbs).1
  have hNegProd :
      -(delta2 * ‖d‖ * ‖c‖) ≤
        -(‖lamTrial - lamStage‖ *
          ‖c + (1 / 2 : ℝ) • Matrix.toEuclideanLin A.transpose d‖) := by
    -- Negating the product comparison reverses its direction.
    nlinarith [hProd]
  exact le_trans hNegProd hInnerLower

/-- Helper for Chapter13 Corollary 13.6.5: Assumption 13.6.2 provides a positive uniform upper
bound on the operator norms `‖B_k‖` for all book indices `k ≥ 1`. -/
theorem hessianApproximationNormBound_of_assumption1362
    (method : @_root_.PowellYuanTrustRegionMethod m n) (h1362 : method.satisfiesAssumption1362) :
    ∃ hB : ℝ, 0 < hB ∧ ∀ k : ℕ, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ hB := by
  -- Extract uniform scalar bounds coordinatewise from the product-bornology boundedness.
  have hCoordBound :
      ∀ i j : Fin n,
        ∃ R : ℝ, 0 < R ∧
          ∀ k : ℕ, 1 ≤ k → ‖method.hessianApproximation k i j‖ ≤ R := by
    intro i j
    let S :
        Set ℝ :=
          Function.eval j ''
            (Function.eval i ''
              (Set.range fun t : ℕ ↦ method.hessianApproximation (t + 1)))
    have hSi :
        Bornology.IsBounded
          (Function.eval i '' (Set.range fun t : ℕ ↦ method.hessianApproximation (t + 1))) :=
      h1362.matrix_bounded.image_eval i
    have hS :
        Bornology.IsBounded S := by
      simpa [S] using hSi.image_eval j
    rcases hS.subset_closedBall (0 : ℝ) with ⟨R0, hR0⟩
    let R : ℝ := max R0 1
    have hR_pos : 0 < R := by
      dsimp [R]
      positivity
    refine ⟨R, hR_pos, ?_⟩
    intro k hk
    have hk_eq : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos (Nat.succ_le_iff.mp hk)
    have hMem0 :
        method.hessianApproximation k ∈ Set.range fun t : ℕ ↦ method.hessianApproximation (t + 1) := by
      refine ⟨k - 1, ?_⟩
      simpa [hk_eq]
    have hMem1 :
        (fun q ↦ method.hessianApproximation k i q : Fin n → ℝ) ∈
          Function.eval i '' (Set.range fun t : ℕ ↦ method.hessianApproximation (t + 1)) :=
      ⟨_, hMem0, rfl⟩
    have hMem2 : method.hessianApproximation k i j ∈ S :=
      ⟨_, hMem1, rfl⟩
    have hclosed : method.hessianApproximation k i j ∈ Metric.closedBall (0 : ℝ) R0 :=
      hR0 hMem2
    have hnorm_le_R0 : ‖method.hessianApproximation k i j‖ ≤ R0 := by
      simpa [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] using hclosed
    exact le_trans hnorm_le_R0 (le_max_left _ _)
  classical
  choose coordBound hcoord_pos hcoord using hCoordBound
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, coordBound i j
  have hMatrixMax :
      ∀ k : ℕ, 1 ≤ k → matrixMaxEntryNorm (method.hessianApproximation k) ≤ M := by
    intro k hk
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      refine Finset.sum_nonneg ?_
      intro i _
      refine Finset.sum_nonneg ?_
      intro j _
      exact (hcoord_pos i j).le
    unfold matrixMaxEntryNorm
    refine (Matrix.norm_le_iff hM_nonneg).2 ?_
    intro i j
    have hcol :
        coordBound i j ≤ ∑ j' : Fin n, coordBound i j' := by
      exact Finset.single_le_sum (fun j' _ ↦ (hcoord_pos i j').le) (Finset.mem_univ j)
    have htotal :
        (∑ j' : Fin n, coordBound i j') ≤ M := by
      dsimp [M]
      exact Finset.single_le_sum
        (fun i' _ ↦ by
          have : 0 ≤ ∑ j' : Fin n, coordBound i' j' := by
            refine Finset.sum_nonneg ?_
            intro j' _
            exact (hcoord_pos i' j').le
          exact this)
        (Finset.mem_univ i)
    exact le_trans (hcoord i j k hk) (le_trans hcol htotal)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    exact (hcoord_pos i j).le
  have hB_pos : 0 < Real.sqrt ((n * n : ℕ) : ℝ) * M + 1 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((n * n : ℕ) : ℝ) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨Real.sqrt ((n * n : ℕ) : ℝ) * M + 1, hB_pos, ?_⟩
  intro k hk
  -- Convert the coordinatewise bound into the operator norm through the max-entry norm.
  calc
    ‖method.hessianApproximation k‖
        ≤ Real.sqrt ((n * n : ℕ) : ℝ) *
            matrixMaxEntryNorm (method.hessianApproximation k) :=
          matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm _
    _ ≤ Real.sqrt ((n * n : ℕ) : ℝ) * M := by
          gcongr
          exact hMatrixMax k hk
    _ ≤ Real.sqrt ((n * n : ℕ) : ℝ) * M + 1 := by linarith

/-- Helper for Chapter13 Corollary 13.6.5: if `‖d̂‖ ≤ (3/5) Δ`, then the reduced trust-region
radius satisfies `(4/5) Δ ≤ Δ̄`. -/
private lemma pointEight_mul_le_reducedTrustRegionRadius_of_hatDirection_small
    (Δ : ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (hΔ_nonneg : 0 ≤ Δ)
    (hSmall :
      ‖powellYuanHatDirection (P̄[A]) d‖ ≤ (3 / 5 : ℝ) * Δ) :
    (4 / 5 : ℝ) * Δ ≤ Δ̄[Δ, A, d] := by
  -- Compare squares first and then take square roots.
  rw [powellYuanReducedTrustRegionRadius_eq]
  have hRadicand_nonneg :
      0 ≤ Δ ^ (2 : ℕ) - ‖powellYuanHatDirection (P̄[A]) d‖ ^ (2 : ℕ) := by
    nlinarith [hΔ_nonneg, hSmall, norm_nonneg (powellYuanHatDirection (P̄[A]) d)]
  have hTarget_nonneg : 0 ≤ (4 / 5 : ℝ) * Δ := by
    nlinarith
  have hSq :
      ((4 / 5 : ℝ) * Δ) ^ (2 : ℕ) ≤
        Δ ^ (2 : ℕ) - ‖powellYuanHatDirection (P̄[A]) d‖ ^ (2 : ℕ) := by
    nlinarith [hΔ_nonneg, hSmall, norm_nonneg (powellYuanHatDirection (P̄[A]) d)]
  have hSqrt := Real.sqrt_le_sqrt hSq
  have hLeft :
      Real.sqrt (((4 / 5 : ℝ) * Δ) ^ (2 : ℕ)) = (4 / 5 : ℝ) * Δ := by
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hTarget_nonneg]
  rw [hLeft] at hSqrt
  exact hSqrt

/-- Helper for Chapter13 Corollary 13.6.5: if `0 ≤ x ≤ M`, then `min (a * x) b` dominates the
linear lower bound `min a (b / M) * x`. -/
private lemma min_mul_lowerBound
    {x M a b : ℝ}
    (hM_pos : 0 < M)
    (hx_nonneg : 0 ≤ x)
    (hx_le : x ≤ M)
    (ha_nonneg : 0 ≤ a)
    (hb_nonneg : 0 ≤ b) :
    min a (b / M) * x ≤ min (a * x) b := by
  -- Bound the target from below by comparing against both branches of the minimum.
  refine le_min ?_ ?_
  · gcongr
    exact min_le_left _ _
  · have hfirst : min a (b / M) * x ≤ (b / M) * x := by
      gcongr
      exact min_le_right _ _
    have hsecond : (b / M) * x ≤ b := by
      calc
        (b / M) * x = b * (x / M) := by ring
        _ ≤ b * 1 := by
          gcongr
          exact (div_le_one hM_pos).2 hx_le
        _ = b := by ring
    exact le_trans hfirst hsecond

/-- Helper for Chapter13 Corollary 13.6.5: a sufficiently small residual forces the projected
shifted gradient to stay uniformly away from zero on every active stage. -/
private lemma projectedBarGradientLowerBoundOfSmallConstraintResidual
    (method : @PredictedReductionRun m n)
    (b2 : ℝ)
    (hb2_nonneg : 0 ≤ b2)
    (hSection13325 :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        powellYuanSection13325
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.radius k)
          (method.constraintBound k)
          b2)
    {M eta delta3 : ℝ}
    (hM_pos : 0 < M)
    (heta_pos : 0 < eta)
    {k : ℕ} (hk : 1 ≤ k)
    (hNotTerm : ¬ method.terminatedAt k)
    (hRadius : method.radius k ≤ M)
    (hProduct :
      ‖(method.constraintJacobian k)⁺‖ * ‖method.hessianApproximation k‖ ≤ eta)
    (hSmallResidual :
      ‖method.constraintResidual k‖ ≤ delta3 * method.radius k)
    (hDelta3 :
      delta3 ≤
        (method.tolerance / (3 * M)) * min 1 (1 / (2 * eta))) :
    method.tolerance / 3 ≤
      ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
        method.constraintJacobianAt (method.iterate k), method.direction k]‖ := by
  -- Rewrite the active-stage stopping test to the source residual form.
  have hStopping :
      method.tolerance <
        ‖method.constraintResidual k‖ +
          ‖method.gradient k -
              Matrix.toEuclideanLin
                (method.constraintJacobianAt (method.iterate k))
                (powellYuanStageMultiplier
                  (method.gradient k)
                  (method.hessianApproximation k)
                  (method.constraintJacobianAt (method.iterate k))
                  (method.direction k))‖ := by
    -- Rewrite the active-stage stopping test to the source residual form.
    have hNotLe :
        ¬ (‖method.constraintResidual k‖ +
              ‖method.gradient k -
                  Matrix.toEuclideanLin
                    (method.constraintJacobianAt (method.iterate k))
                    (powellYuanStageMultiplier
                      (method.gradient k)
                      (method.hessianApproximation k)
                      (method.constraintJacobianAt (method.iterate k))
                      (method.direction k))‖ ≤
            method.tolerance) := by
      intro hle
      apply hNotTerm
      rw [PowellYuanTrustRegionMethod.terminatedAt_iff, powellYuanStoppingResidual_eq]
      simpa [method.constraintJacobian_eq_at hk, method.multiplier_eq_stageMultiplier k hk] using hle
    exact lt_of_not_ge hNotLe
  have hDelta3Tol :
      delta3 ≤ method.tolerance / (3 * M) := by
    -- First drop the product-bound branch from the minimum.
    have hMin_left : min (1 : ℝ) (1 / (2 * eta)) ≤ 1 := min_le_left _ _
    have hCoeff_nonneg : 0 ≤ method.tolerance / (3 * M) := by
      exact div_nonneg method.tolerance_pos.le (mul_nonneg (by norm_num) hM_pos.le)
    calc
      delta3 ≤
          (method.tolerance / (3 * M)) * min 1 (1 / (2 * eta)) := hDelta3
      _ ≤ (method.tolerance / (3 * M)) * 1 := by
            exact mul_le_mul_of_nonneg_left hMin_left hCoeff_nonneg
      _ = method.tolerance / (3 * M) := by ring
  have hResidualTolThird :
      ‖method.constraintResidual k‖ ≤ method.tolerance / 3 := by
    -- Use the radius bound `Δ_k ≤ M` to convert the small-residual regime into `(13.6.33)`.
    have hRadius_nonneg : 0 ≤ method.radius k := (method.radius_pos k hk).le
    have hCoeff_nonneg : 0 ≤ method.tolerance / (3 * M) := by
      exact div_nonneg method.tolerance_pos.le (mul_nonneg (by norm_num) hM_pos.le)
    calc
      ‖method.constraintResidual k‖ ≤ delta3 * method.radius k := hSmallResidual
      _ ≤ (method.tolerance / (3 * M)) * method.radius k := by
            exact mul_le_mul_of_nonneg_right hDelta3Tol hRadius_nonneg
      _ ≤ (method.tolerance / (3 * M)) * M := by
            exact mul_le_mul_of_nonneg_left hRadius hCoeff_nonneg
      _ = method.tolerance / 3 := by
            field_simp [hM_pos.ne']
            all_goals ring
  have hResidualModelLower :
      (2 * method.tolerance) / 3 ≤
        ‖method.gradient k -
            Matrix.toEuclideanLin
              (method.constraintJacobianAt (method.iterate k))
              (powellYuanStageMultiplier
                (method.gradient k)
                (method.hessianApproximation k)
                (method.constraintJacobianAt (method.iterate k))
                (method.direction k))‖ := by
    -- The stopping residual is `‖c_k‖ + ‖g_k - A_k λ_k‖`, so the model term must carry the
    -- remaining `2 ε / 3`.
    linarith
  have hSubproblem := method.direction_subproblem_at hk hNotTerm
  have hConstraint :
      ‖cdtConstraintResidual
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k)‖ ≤
        method.constraintBound k := hSubproblem.2.1
  have hRank :
      Matrix.rank (method.constraintJacobian k) = m := by
    -- Assumption 13.6.2 supplies full column rank at every active stage.
    simpa [method.constraintJacobian_eq_at hk] using
      method.assumption1362.jacobian_fullColumnRank
        (method.iterate k)
        (method.assumption1362.iterate_mem_omega k hk)
  have hResidualNormLe :
      ‖cdtConstraintResidual
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k)‖ ≤
        ‖method.constraintResidual k‖ := by
    -- The Section 13.3 branch hypothesis turns the Step-2 feasibility bound into `‖c_k + A_k^T
    -- d_k‖ ≤ ‖c_k‖`.
    exact
      constraintResidualNorm_le_constraintResidual_of_section13325
        (c := method.constraintResidual k)
        (A := method.constraintJacobian k)
        (d := method.direction k)
        (Δ := method.radius k)
        (ξ := method.constraintBound k)
        (b2 := b2)
        hb2_nonneg
        (method.radius_pos k hk).le
        hRank
        (hSection13325 k hk hNotTerm)
        hConstraint
  have hHatNorm :
      ‖powellYuanHatDirection
          (P̄[method.constraintJacobianAt (method.iterate k)])
          (method.direction k)‖ ≤
        2 * ‖(method.constraintJacobian k)⁺‖ * ‖method.constraintResidual k‖ := by
    -- Normalize the stage Jacobian once and then apply the standard hat-direction estimate.
    simpa [method.constraintJacobian_eq_at hk] using
      hatDirectionNorm_le_twoMulPseudoinverseMulConstraintNorm
        (A := method.constraintJacobian k)
        (c := method.constraintResidual k)
        (d := method.direction k)
        hResidualNormLe
  have hBdHatNorm :
      ‖Matrix.toEuclideanLin
          (method.hessianApproximation k)
          (powellYuanHatDirection
            (P̄[method.constraintJacobianAt (method.iterate k)])
            (method.direction k))‖ ≤
        2 * eta * ‖method.constraintResidual k‖ := by
    -- Combine the operator-norm estimate with the uniform product bound.
    have hMulVec :
        ‖Matrix.toEuclideanLin
            (method.hessianApproximation k)
            (powellYuanHatDirection
              (P̄[method.constraintJacobianAt (method.iterate k)])
              (method.direction k))‖ ≤
          ‖method.hessianApproximation k‖ *
            ‖powellYuanHatDirection
                (P̄[method.constraintJacobianAt (method.iterate k)])
                (method.direction k)‖ := by
      simpa [Matrix.toEuclideanLin_apply] using
        (Matrix.l2_opNorm_mulVec
          (A := method.hessianApproximation k)
          (powellYuanHatDirection
            (P̄[method.constraintJacobianAt (method.iterate k)])
            (method.direction k)))
    have hProduct' :
        ‖method.hessianApproximation k‖ * ‖(method.constraintJacobian k)⁺‖ ≤ eta := by
      simpa [mul_comm] using hProduct
    calc
      ‖Matrix.toEuclideanLin
          (method.hessianApproximation k)
          (powellYuanHatDirection
            (P̄[method.constraintJacobianAt (method.iterate k)])
            (method.direction k))‖
          ≤ ‖method.hessianApproximation k‖ *
              ‖powellYuanHatDirection
                  (P̄[method.constraintJacobianAt (method.iterate k)])
                  (method.direction k)‖ := hMulVec
      _ ≤ ‖method.hessianApproximation k‖ *
            (2 * ‖(method.constraintJacobian k)⁺‖ *
              ‖method.constraintResidual k‖) := by
              gcongr
      _ ≤ 2 * eta * ‖method.constraintResidual k‖ := by
            nlinarith [hProduct', norm_nonneg (method.constraintResidual k)]
  have hDelta3Eta :
      delta3 ≤ method.tolerance / (6 * M * eta) := by
    -- This is the `A_k⁺ B_k` part of the small-residual threshold.
    have hMin_right : min (1 : ℝ) (1 / (2 * eta)) ≤ 1 / (2 * eta) := min_le_right _ _
    have hCoeff_nonneg : 0 ≤ method.tolerance / (3 * M) := by
      exact div_nonneg method.tolerance_pos.le (mul_nonneg (by norm_num) hM_pos.le)
    calc
      delta3 ≤
          (method.tolerance / (3 * M)) * min 1 (1 / (2 * eta)) := hDelta3
      _ ≤ (method.tolerance / (3 * M)) * (1 / (2 * eta)) := by
            exact mul_le_mul_of_nonneg_left hMin_right hCoeff_nonneg
      _ = method.tolerance / (6 * M * eta) := by
            field_simp [heta_pos.ne', hM_pos.ne']
            all_goals ring
  have hBdHatTolThird :
      ‖Matrix.toEuclideanLin
          (method.hessianApproximation k)
          (powellYuanHatDirection
            (P̄[method.constraintJacobianAt (method.iterate k)])
            (method.direction k))‖ ≤
        method.tolerance / 3 := by
    -- The `B_k d̂_k` correction is absorbed by the product-bound part of the same threshold.
    have hRadius_nonneg : 0 ≤ method.radius k := (method.radius_pos k hk).le
    have hTwoEta_nonneg : 0 ≤ 2 * eta := by nlinarith [heta_pos]
    have hScale_nonneg : 0 ≤ method.tolerance / (6 * M * eta) := by
      exact
        div_nonneg
          method.tolerance_pos.le
          (mul_nonneg (mul_nonneg (by norm_num) hM_pos.le) heta_pos.le)
    calc
      ‖Matrix.toEuclideanLin
          (method.hessianApproximation k)
          (powellYuanHatDirection
            (P̄[method.constraintJacobianAt (method.iterate k)])
            (method.direction k))‖
          ≤ 2 * eta * ‖method.constraintResidual k‖ := hBdHatNorm
      _ ≤ 2 * eta * (delta3 * method.radius k) := by
            exact mul_le_mul_of_nonneg_left hSmallResidual hTwoEta_nonneg
      _ ≤ 2 * eta * ((method.tolerance / (6 * M * eta)) * method.radius k) := by
            have hStep :
                delta3 * method.radius k ≤
                  (method.tolerance / (6 * M * eta)) * method.radius k := by
              exact mul_le_mul_of_nonneg_right hDelta3Eta hRadius_nonneg
            exact mul_le_mul_of_nonneg_left hStep hTwoEta_nonneg
      _ ≤ 2 * eta * ((method.tolerance / (6 * M * eta)) * M) := by
            exact
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hRadius hScale_nonneg)
                hTwoEta_nonneg
      _ = method.tolerance / 3 := by
            field_simp [heta_pos.ne', hM_pos.ne']
            all_goals ring
  have hProjectedResidualRewrite :
      method.gradient k -
          Matrix.toEuclideanLin
            (method.constraintJacobianAt (method.iterate k))
            (powellYuanStageMultiplier
              (method.gradient k)
              (method.hessianApproximation k)
              (method.constraintJacobianAt (method.iterate k))
              (method.direction k)) =
        P̄ḡ[method.gradient k, method.hessianApproximation k,
          method.constraintJacobianAt (method.iterate k), method.direction k] -
          Matrix.toEuclideanLin
            (method.hessianApproximation k)
            (powellYuanHatDirection
              (P̄[method.constraintJacobianAt (method.iterate k)])
              (method.direction k)) := by
    -- Rewrite the residual once in the canonical projected-gradient normal form.
    simpa using
      projectedResidual_eq_projectedBarGradient_sub_hatCorrection
        (g := method.gradient k)
        (B := method.hessianApproximation k)
        (A := method.constraintJacobianAt (method.iterate k))
        (d := method.direction k)
  have hProjectedResidualUpper :
      ‖method.gradient k -
          Matrix.toEuclideanLin
            (method.constraintJacobianAt (method.iterate k))
            (powellYuanStageMultiplier
              (method.gradient k)
              (method.hessianApproximation k)
              (method.constraintJacobianAt (method.iterate k))
              (method.direction k))‖ ≤
        ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
            method.constraintJacobianAt (method.iterate k), method.direction k]‖ +
          ‖Matrix.toEuclideanLin
              (method.hessianApproximation k)
              (powellYuanHatDirection
                (P̄[method.constraintJacobianAt (method.iterate k)])
                (method.direction k))‖ := by
    -- Compare the true residual with the projected shifted gradient plus the explicit correction.
    rw [hProjectedResidualRewrite]
    exact norm_sub_le _ _
  -- Once both correction terms are below `ε / 3`, the projected shifted gradient carries the
  -- remaining `ε / 3`.
  linarith

/-- Helper for Chapter13 Corollary 13.6.5: scaling a vector by `t / ‖v‖` yields a step whose norm
is bounded by `t`. -/
private lemma scaledVector_norm_le
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht_nonneg : 0 ≤ t) :
    ‖((t / ‖v‖ : ℝ) • v : EuclideanSpace ℝ (Fin n))‖ ≤ t := by
  -- Split off the zero-vector branch so the division-by-zero case collapses immediately.
  by_cases hv : v = 0
  · simp [hv, ht_nonneg]
  · have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hdiv : (t / ‖v‖) * ‖v‖ = t := by
      field_simp [hv_norm_pos.ne']
    calc
      ‖((t / ‖v‖ : ℝ) • v : EuclideanSpace ℝ (Fin n))‖ = |t / ‖v‖| * ‖v‖ := norm_smul _ _
      _ = (t / ‖v‖) * ‖v‖ := by
            rw [abs_of_nonneg (div_nonneg ht_nonneg (norm_nonneg _))]
      _ ≤ t := by simpa [hdiv]

/-- Helper for Chapter13 Corollary 13.6.5: the plain projected gradient `P̄[A] g` lies in the
orthogonal complement of `range(A)`. -/
private lemma projectedGradient_mem_rangeOrthogonal
    (A : Matrix (Fin n) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (P̄[A]) g ∈ A.toEuclideanLin.rangeᗮ := by
  -- This is just the projector-range statement specialized to the unshifted gradient.
  exact projector_apply_mem_rangeOrthogonal (A := A) (u := g)

/-- Helper for Chapter13 Corollary 13.6.5: pairing `g` with its projected component `P̄[A] g`
returns the squared norm of that projected component. -/
private lemma gradient_inner_projectedGradient_eq_normSq
    (A : Matrix (Fin n) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    inner ℝ g (Matrix.toEuclideanLin (P̄[A]) g) =
      ‖Matrix.toEuclideanLin (P̄[A]) g‖ ^ (2 : ℕ) := by
  let proj : EuclideanSpace ℝ (Fin n) :=
    ((A.toEuclideanLin.range.orthogonalProjectionOnto g : A.toEuclideanLin.range) :
      EuclideanSpace ℝ (Fin n))
  let pgrad : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (P̄[A]) g
  have hpgrad_eq :
      pgrad = g - proj := by
    -- Rewrite `P̄[A] g` as the orthogonal-complement component of `g`.
    dsimp [pgrad, proj]
    simpa using projectedDirection_eq_sub_rangeProjection (A := A) (d := g)
  have hdecomp : g = pgrad + proj := sub_eq_iff_eq_add.mp hpgrad_eq.symm
  have horth : inner ℝ proj pgrad = 0 := by
    -- The range projection is orthogonal to the projected complement.
    have horth' : inner ℝ pgrad proj = 0 := by
      exact
        (Submodule.mem_orthogonal' _ _).1
          (projectedGradient_mem_rangeOrthogonal (A := A) (g := g))
          _
          (A.toEuclideanLin.range.orthogonalProjectionOnto g).2
    simpa [real_inner_comm] using horth'
  -- Expand `g` along the orthogonal decomposition and keep only the self-pairing term.
  calc
    inner ℝ g pgrad = inner ℝ (pgrad + proj) pgrad := by rw [hdecomp]
    _ = inner ℝ pgrad pgrad + inner ℝ proj pgrad := by rw [inner_add_left]
    _ = inner ℝ pgrad pgrad := by rw [horth, add_zero]
    _ = ‖pgrad‖ ^ (2 : ℕ) := by rw [real_inner_self_eq_norm_sq]

/-- Helper for Chapter13 Corollary 13.6.5: the hat direction is orthogonal to the plain
projected gradient `P̄[A] g`. -/
private lemma hatDirection_inner_projectedGradient_eq_zero
    (A : Matrix (Fin n) (Fin m) ℝ)
    (g d : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (powellYuanHatDirection (P̄[A]) d) (Matrix.toEuclideanLin (P̄[A]) g) = 0 := by
  -- Pair the range component `d̂` with the orthogonal-complement component `P̄ g`.
  have horth :
      inner ℝ (Matrix.toEuclideanLin (P̄[A]) g) (powellYuanHatDirection (P̄[A]) d) = 0 := by
    exact
      (Submodule.mem_orthogonal' _ _).1
        (projectedGradient_mem_rangeOrthogonal (A := A) (g := g))
        _
        (hatDirection_mem_range (A := A) (d := d))
  simpa [real_inner_comm] using horth

/-- Helper for Chapter13 Corollary 13.6.5: a Step-2 minimizer dominates every feasible competitor
for the CDT objective. -/
private lemma cdtObjective_le_of_isCdtSolution
    (B : Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (Δ ξ : ℝ)
    (d s : EuclideanSpace ℝ (Fin n))
    (hsol : IsCdtSolution B g A c Δ ξ d)
    (hs : s ∈ cdtFeasibleSet Δ ξ c A) :
    cdtObjective B g d ≤ cdtObjective B g s := by
  -- Unpack the global minimizer field and apply it to the chosen feasible competitor.
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ d).1 hsol
  exact hsol_data.2 hs

/-- Helper for Chapter13 Corollary 13.6.5: the negative projected-gradient trial preserves the
linearized residual because both projected pieces are annihilated by `Aᵀ`. -/
private lemma projectedGradientTrialStep_residual_eq_constraintResidual
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    cdtConstraintResidual c A
      (powellYuanHatDirection (P̄[A]) d -
        ((t / ‖Matrix.toEuclideanLin (P̄[A]) g‖ : ℝ) • Matrix.toEuclideanLin (P̄[A]) g)) =
      cdtConstraintResidual c A d := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := Matrix.toEuclideanLin (P̄[A]) g
  have hdBar_zero : Matrix.toEuclideanLin A.transpose dBar = 0 := by
    -- The tangential projected step lies in the orthogonal complement of `range(A)`.
    apply orthogonalComplement_eq_zero_under_transpose (A := A)
    simpa [dBar] using projector_apply_mem_rangeOrthogonal (A := A) (u := d)
  have hpgrad_zero : Matrix.toEuclideanLin A.transpose pgrad = 0 := by
    -- The plain projected gradient lies in the same orthogonal complement.
    apply orthogonalComplement_eq_zero_under_transpose (A := A)
    simpa [pgrad] using projectedGradient_mem_rangeOrthogonal (A := A) (g := g)
  have hHat_image :
      Matrix.toEuclideanLin A.transpose dHat =
        Matrix.toEuclideanLin A.transpose d := by
    -- Insert the vanishing tangential part into the transpose image.
    calc
      Matrix.toEuclideanLin A.transpose dHat
          = Matrix.toEuclideanLin A.transpose dHat +
              Matrix.toEuclideanLin A.transpose dBar := by
                rw [hdBar_zero, add_zero]
      _ = Matrix.toEuclideanLin A.transpose (dHat + dBar) := by
            rw [LinearMap.map_add]
      _ = Matrix.toEuclideanLin A.transpose d := by
            rw [hatDirection_add_projectedDirection]
  -- Expand the affine residual and eliminate both projected pieces under `Aᵀ`.
  calc
    cdtConstraintResidual c A
        (powellYuanHatDirection (P̄[A]) d -
          ((t / ‖Matrix.toEuclideanLin (P̄[A]) g‖ : ℝ) • Matrix.toEuclideanLin (P̄[A]) g))
        = c + Matrix.toEuclideanLin A.transpose dHat := by
            simp [cdtConstraintResidual, dHat, pgrad, LinearMap.map_sub, LinearMap.map_smul,
              hpgrad_zero]
    _ = c + Matrix.toEuclideanLin A.transpose d := by rw [hHat_image]
    _ = cdtConstraintResidual c A d := by rfl

/-- Helper for Chapter13 Corollary 13.6.5: the explicit negative projected-gradient trial stays
feasible whenever its scalar parameter is bounded by the reduced trust-region radius. -/
private lemma projectedGradientTrial_mem_cdtFeasibleSet
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (Δ ξ : ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (hsol : IsCdtSolution (0 : Matrix (Fin n) (Fin n) ℝ) g A c Δ ξ d)
    {t : ℝ}
    (ht_nonneg : 0 ≤ t)
    (ht_le : t ≤ Δ̄[Δ, A, d]) :
    powellYuanHatDirection (P̄[A]) d -
        ((t / ‖Matrix.toEuclideanLin (P̄[A]) g‖ : ℝ) • Matrix.toEuclideanLin (P̄[A]) g) ∈
      cdtFeasibleSet Δ ξ c A := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let pgrad := Matrix.toEuclideanLin (P̄[A]) g
  let trial := dHat - ((t / ‖pgrad‖ : ℝ) • pgrad)
  have hsol_data :
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g) (cdtFeasibleSet Δ ξ c A) d :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn (0 : Matrix (Fin n) (Fin n) ℝ) g A c Δ ξ d).1
      hsol
  have hfeas : ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ :=
    (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hsol_data.1
  have hDelta_nonneg : 0 ≤ Δ := le_trans (norm_nonneg _) hfeas.1
  have hHat_norm_le : ‖dHat‖ ≤ Δ := by
    -- Orthogonal projection onto the range does not increase the norm.
    calc
      ‖dHat‖ = ‖A.toEuclideanLin.range.orthogonalProjectionOnto d‖ := by
        dsimp [dHat]
        rw [hatDirection_eq_rangeProjection]
        change
          ‖↑(A.toEuclideanLin.range.orthogonalProjectionOnto d)‖ =
            ‖↑(A.toEuclideanLin.range.orthogonalProjectionOnto d)‖
        rfl
      _ ≤ ‖d‖ := by
            simpa using
              (Submodule.norm_orthogonalProjectionOnto_apply_le (K := A.toEuclideanLin.range) d)
      _ ≤ Δ := hfeas.1
  have hscale_norm_le :
      ‖((t / ‖pgrad‖ : ℝ) • pgrad : EuclideanSpace ℝ (Fin n))‖ ≤ t :=
    scaledVector_norm_le (v := pgrad) ht_nonneg
  have htrial_sq :
      ‖trial‖ ^ (2 : ℕ) ≤ ‖dHat‖ ^ (2 : ℕ) + t ^ (2 : ℕ) := by
    -- Orthogonality splits the squared norm of the projected trial step.
    have horth0 : inner ℝ dHat pgrad = 0 := by
      simpa [dHat, pgrad] using
        hatDirection_inner_projectedGradient_eq_zero (A := A) (g := g) (d := d)
    have horth :
        inner ℝ dHat (((t / ‖pgrad‖ : ℝ) • pgrad : EuclideanSpace ℝ (Fin n))) = 0 := by
      simpa [inner_smul_right, horth0]
    have hsplit :
        ‖trial‖ ^ (2 : ℕ) =
          ‖dHat‖ ^ (2 : ℕ) +
            ‖((t / ‖pgrad‖ : ℝ) • pgrad : EuclideanSpace ℝ (Fin n))‖ ^ (2 : ℕ) := by
      simpa [trial, dHat, pgrad, pow_two] using
        (norm_sub_sq_eq_norm_sq_add_norm_sq_real
          (x := dHat)
          (y := ((t / ‖pgrad‖ : ℝ) • pgrad : EuclideanSpace ℝ (Fin n)))
          horth)
    nlinarith [hsplit, hscale_norm_le,
      norm_nonneg (((t / ‖pgrad‖ : ℝ) • pgrad : EuclideanSpace ℝ (Fin n))), norm_nonneg dHat,
      ht_nonneg]
  have hbase_nonneg : 0 ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    nlinarith [hHat_norm_le, hDelta_nonneg, norm_nonneg dHat]
  have ht_sq :
      t ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ) := by
    -- The reduced radius records the remaining squared trust-region budget.
    rw [powellYuanReducedTrustRegionRadius_eq] at ht_le
    nlinarith [ht_nonneg, ht_le, Real.sq_sqrt hbase_nonneg]
  have htrial_norm : ‖trial‖ ≤ Δ := by
    -- Compare squared norms and use the nonnegativity of the trust-region radius.
    have htrial_sq_le : ‖trial‖ ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) := by
      nlinarith [htrial_sq, ht_sq]
    nlinarith [htrial_sq_le, norm_nonneg trial, hDelta_nonneg]
  have htrial_residual :
      ‖cdtConstraintResidual c A trial‖ ≤ ξ := by
    -- The projected trial leaves the linearized residual unchanged.
    rw [projectedGradientTrialStep_residual_eq_constraintResidual
      (g := g) (A := A) (c := c) (d := d) (t := t)]
    exact hfeas.2
  -- Package the trust-region and residual bounds back into feasible-set membership.
  rw [mem_cdtFeasibleSet_iff]
  simpa [trial, dHat, pgrad] using And.intro htrial_norm htrial_residual

/-- Helper for Chapter13 Corollary 13.6.5: in the zero-Hessian branch, comparing the Step-2
minimizer with the negative projected-gradient trial yields the direct linear decrease bound
needed for the corollary tail. -/
private lemma zeroHessianProjectedGradientCoreLowerBound
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin m))
    (Δ ξ : ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (hsol : IsCdtSolution (0 : Matrix (Fin n) (Fin n) ℝ) g A c Δ ξ d)
    {t : ℝ}
    (ht_nonneg : 0 ≤ t)
    (ht_le : t ≤ Δ̄[Δ, A, d]) :
    t * ‖Matrix.toEuclideanLin (P̄[A]) g‖ ≤
      -inner ℝ
        (g - Matrix.toEuclideanLin A (powellYuanStageMultiplier g (0 : Matrix (Fin n) (Fin n) ℝ) A d))
        d := by
  let dHat := powellYuanHatDirection (P̄[A]) d
  let dBar := Matrix.toEuclideanLin (P̄[A]) d
  let pgrad := Matrix.toEuclideanLin (P̄[A]) g
  let α : ℝ := t / ‖pgrad‖
  let trial := dHat - α • pgrad
  have htrialFeasible :
      trial ∈ cdtFeasibleSet Δ ξ c A := by
    -- The projected competitor is feasible up to the reduced radius.
    simpa [trial, dHat, pgrad, α] using
      projectedGradientTrial_mem_cdtFeasibleSet
        (g := g)
        (A := A)
        (c := c)
        (Δ := Δ)
        (ξ := ξ)
        (d := d)
        hsol
        ht_nonneg
        ht_le
  have hcompare :
      cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g d ≤
        cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g trial :=
    cdtObjective_le_of_isCdtSolution
      (B := (0 : Matrix (Fin n) (Fin n) ℝ))
      (g := g)
      (A := A)
      (c := c)
      (Δ := Δ)
      (ξ := ξ)
      (d := d)
      (s := trial)
      hsol
      htrialFeasible
  let proj : EuclideanSpace ℝ (Fin n) :=
    ((A.toEuclideanLin.range.orthogonalProjectionOnto g : A.toEuclideanLin.range) :
      EuclideanSpace ℝ (Fin n))
  have hpgrad_eq : pgrad = g - proj := by
    -- Rewrite `P̄[A] g` as the orthogonal-complement component of `g`.
    dsimp [pgrad, proj]
    simpa using projectedDirection_eq_sub_rangeProjection (A := A) (d := g)
  have hg_decomp : g = pgrad + proj := sub_eq_iff_eq_add.mp hpgrad_eq.symm
  have hproj_dBar : inner ℝ proj dBar = 0 := by
    -- The range component of `g` is orthogonal to the projected step `P̄ d`.
    have hproj_dBar' : inner ℝ dBar proj = 0 := by
      exact
        (Submodule.mem_orthogonal' _ _).1
          (projector_apply_mem_rangeOrthogonal (A := A) (u := d))
          _
          (A.toEuclideanLin.range.orthogonalProjectionOnto g).2
    simpa [real_inner_comm] using hproj_dBar'
  have hg_dBar : inner ℝ g dBar = inner ℝ pgrad dBar := by
    -- Only the projected component of `g` contributes against `P̄ d`.
    calc
      inner ℝ g dBar = inner ℝ (pgrad + proj) dBar := by rw [hg_decomp]
      _ = inner ℝ pgrad dBar + inner ℝ proj dBar := by rw [inner_add_left]
      _ = inner ℝ pgrad dBar := by rw [hproj_dBar, add_zero]
  have hgpgrad :
      inner ℝ g pgrad = ‖pgrad‖ ^ (2 : ℕ) := by
    simpa [pgrad] using gradient_inner_projectedGradient_eq_normSq (A := A) (g := g)
  have hleft :
      cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g d =
        cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g dHat +
          inner ℝ pgrad dBar := by
    -- Rewrite the actual Step-2 objective in the `d̂ + P̄ d` coordinates.
    calc
      cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g d = inner ℝ g d := by
        simp [cdtObjective]
      _ = inner ℝ g (dHat + dBar) := by
            rw [← hatDirection_add_projectedDirection (A := A) (d := d)]
      _ = inner ℝ g dHat + inner ℝ g dBar := by
            rw [inner_add_right]
      _ = cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g dHat + inner ℝ pgrad dBar := by
            simp [cdtObjective, hg_dBar]
  have hright :
      cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g trial =
        cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g dHat -
          α * ‖pgrad‖ ^ (2 : ℕ) := by
    -- The trial objective is the hat-direction term minus the projected-gradient decrease.
    calc
      cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g trial = inner ℝ g trial := by
        simp [cdtObjective, trial]
      _ = inner ℝ g dHat - α * inner ℝ g pgrad := by
            simp [trial, inner_sub_right, inner_smul_right, α]
      _ = cdtObjective (0 : Matrix (Fin n) (Fin n) ℝ) g dHat -
            α * ‖pgrad‖ ^ (2 : ℕ) := by
            simp [cdtObjective, hgpgrad]
  have hProjectedDecrease :
      inner ℝ pgrad dBar ≤ -α * ‖pgrad‖ ^ (2 : ℕ) := by
    linarith [hcompare, hleft, hright]
  have halpha :
      α * ‖pgrad‖ ^ (2 : ℕ) = t * ‖pgrad‖ := by
    -- Simplify the scalar factor once, splitting off the zero projected-gradient branch.
    by_cases hpgrad : pgrad = 0
    · simp [α, hpgrad]
    · have hpgrad_pos : 0 < ‖pgrad‖ := norm_pos_iff.mpr hpgrad
      dsimp [α]
      field_simp [hpgrad_pos.ne']
  have hpgrad_d :
      inner ℝ pgrad d = inner ℝ pgrad dBar := by
    -- The projected gradient is orthogonal to the normal component `d̂`.
    calc
      inner ℝ pgrad d = inner ℝ pgrad (dHat + dBar) := by
        rw [← hatDirection_add_projectedDirection (A := A) (d := d)]
      _ = inner ℝ pgrad dHat + inner ℝ pgrad dBar := by
            rw [inner_add_right]
      _ = inner ℝ pgrad dBar := by
            have horth :
                inner ℝ pgrad dHat = 0 := by
              simpa [real_inner_comm, dHat, pgrad] using
                hatDirection_inner_projectedGradient_eq_zero (A := A) (g := g) (d := d)
            rw [horth, zero_add]
  have hResidualRewrite :
      g - Matrix.toEuclideanLin A (powellYuanStageMultiplier g (0 : Matrix (Fin n) (Fin n) ℝ) A d) =
        pgrad := by
    -- The `g - A λ` residual is exactly the plain projected gradient when `B = 0`.
    calc
      g - Matrix.toEuclideanLin A (powellYuanStageMultiplier g (0 : Matrix (Fin n) (Fin n) ℝ) A d)
          =
            P̄ḡ[g, (0 : Matrix (Fin n) (Fin n) ℝ), A, d] -
              Matrix.toEuclideanLin (0 : Matrix (Fin n) (Fin n) ℝ)
                (powellYuanHatDirection (P̄[A]) d) := by
                  simpa using
                    projectedResidual_eq_projectedBarGradient_sub_hatCorrection
                      (g := g)
                      (B := (0 : Matrix (Fin n) (Fin n) ℝ))
                      (A := A)
                      (d := d)
      _ = P̄ḡ[g, (0 : Matrix (Fin n) (Fin n) ℝ), A, d] := by simp
      _ = pgrad := by
            simp [pgrad, powellYuanProjectedBarGradient_eq, powellYuanBarGradient_eq]
  -- Convert the trial comparison into the predicted-reduction core inequality.
  have hCore :
      t * ‖pgrad‖ ≤ -inner ℝ pgrad d := by
    rw [hpgrad_d]
    rw [← halpha]
    nlinarith
  simpa [pgrad, hResidualRewrite] using hCore

/-- Helper for Chapter13 Corollary 13.6.5: the small-residual regime implies the reduced
trust-region radius lower bound `(4 / 5) Δ_k ≤ Δ̄_k`. -/
private lemma reducedTrustRegionRadiusLowerBoundOfSmallConstraintResidual
    (method : @PredictedReductionRun m n)
    (b2 : ℝ)
    (hb2_nonneg : 0 ≤ b2)
    (hSection13325 :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        powellYuanSection13325
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.radius k)
          (method.constraintBound k)
          b2)
    {aPlus delta3 : ℝ}
    (haPlus_pos : 0 < aPlus)
    {k : ℕ} (hk : 1 ≤ k)
    (hNotTerm : ¬ method.terminatedAt k)
    (hPseudoinverse :
      ‖(method.constraintJacobian k)⁺‖ ≤ aPlus)
    (hSmallResidual :
      ‖method.constraintResidual k‖ ≤ delta3 * method.radius k)
    (hDelta3 : delta3 ≤ 3 / (10 * aPlus)) :
    (4 / 5 : ℝ) * method.radius k ≤
      Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k), method.direction k] := by
  have hSubproblem := method.direction_subproblem_at hk hNotTerm
  have hConstraint :
      ‖cdtConstraintResidual
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k)‖ ≤
        method.constraintBound k := hSubproblem.2.1
  have hRank :
      Matrix.rank (method.constraintJacobian k) = m := by
    -- Assumption 13.6.2 supplies full column rank at every active stage.
    simpa [method.constraintJacobian_eq_at hk] using
      method.assumption1362.jacobian_fullColumnRank
        (method.iterate k)
        (method.assumption1362.iterate_mem_omega k hk)
  have hResidualNormLe :
      ‖cdtConstraintResidual
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k)‖ ≤
        ‖method.constraintResidual k‖ := by
    -- Reuse the Section 13.3 residual decrease package once more.
    exact
      constraintResidualNorm_le_constraintResidual_of_section13325
        (c := method.constraintResidual k)
        (A := method.constraintJacobian k)
        (d := method.direction k)
        (Δ := method.radius k)
        (ξ := method.constraintBound k)
        (b2 := b2)
        hb2_nonneg
        (method.radius_pos k hk).le
        hRank
        (hSection13325 k hk hNotTerm)
        hConstraint
  have hHatNorm :
      ‖powellYuanHatDirection
          (P̄[method.constraintJacobianAt (method.iterate k)])
          (method.direction k)‖ ≤
        (3 / 5 : ℝ) * method.radius k := by
    -- The pseudoinverse bound and the small-residual regime imply `‖d̂_k‖ ≤ (3 / 5) Δ_k`.
    calc
      ‖powellYuanHatDirection
          (P̄[method.constraintJacobianAt (method.iterate k)])
          (method.direction k)‖
          = ‖powellYuanHatDirection
              (P̄[method.constraintJacobian k])
              (method.direction k)‖ := by
                simp [method.constraintJacobian_eq_at hk]
      _ ≤ 2 * ‖(method.constraintJacobian k)⁺‖ * ‖method.constraintResidual k‖ := by
            exact
              hatDirectionNorm_le_twoMulPseudoinverseMulConstraintNorm
                (A := method.constraintJacobian k)
                (c := method.constraintResidual k)
                (d := method.direction k)
                hResidualNormLe
      _ ≤ 2 * aPlus * ‖method.constraintResidual k‖ := by
            gcongr
      _ ≤ 2 * aPlus * (delta3 * method.radius k) := by
            gcongr
      _ ≤ (3 / 5 : ℝ) * method.radius k := by
            have hRadius_nonneg : 0 ≤ method.radius k := (method.radius_pos k hk).le
            calc
              2 * aPlus * (delta3 * method.radius k)
                  ≤ 2 * aPlus * ((3 / (10 * aPlus)) * method.radius k) := by
                    gcongr
              _ = (3 / 5 : ℝ) * method.radius k := by
                    field_simp [haPlus_pos.ne']
                    ring
  -- Apply the scalar reduced-radius comparison after the hat-direction estimate is normalized.
  exact
    pointEight_mul_le_reducedTrustRegionRadius_of_hatDirection_small
      (Δ := method.radius k)
      (A := method.constraintJacobianAt (method.iterate k))
      (d := method.direction k)
      (method.radius_pos k hk).le
      hHatNorm

/-- Helper for Chapter13 Corollary 13.6.5: in the positive-curvature branch, the imported
projected-core term dominates the uniform source min-expression used for the corollary. -/
private lemma projectedCoreLowerBoundOfPositiveHessianNorm
    {eps Δ hB Bnorm xi DeltaBar : ℝ}
    (heps_nonneg : 0 ≤ eps)
    (hΔ_nonneg : 0 ≤ Δ)
    (hB_pos : 0 < hB)
    (hBnorm_pos : 0 < Bnorm)
    (hBnorm_le : Bnorm ≤ hB)
    (hxi : eps / 3 ≤ xi)
    (hDeltaBar : (4 / 5 : ℝ) * Δ ≤ DeltaBar) :
    (eps / 12 : ℝ) * min ((4 / 5 : ℝ) * Δ) (eps / (6 * hB)) ≤
      (1 / 4 : ℝ) * xi * min DeltaBar (xi / (2 * Bnorm)) := by
  have hxi_nonneg : 0 ≤ xi := by
    linarith
  have hSecond :
      eps / (6 * hB) ≤ xi / (2 * Bnorm) := by
    -- Compare the curvature branch against the stronger `xi / (2 * ‖B_k‖)` denominator.
    field_simp [hB_pos.ne', hBnorm_pos.ne']
    nlinarith
  have hMin_nonneg :
      0 ≤ min ((4 / 5 : ℝ) * Δ) (eps / (6 * hB)) := by
    refine le_min ?_ ?_
    · nlinarith
    · positivity
  have hMin_le :
      min ((4 / 5 : ℝ) * Δ) (eps / (6 * hB)) ≤
        min DeltaBar (xi / (2 * Bnorm)) := by
    exact min_le_min hDeltaBar hSecond
  have hCoeff :
      eps / 12 ≤ (1 / 4 : ℝ) * xi := by
    linarith
  -- Compare first the scalar coefficient, then the minimum term.
  calc
    (eps / 12 : ℝ) * min ((4 / 5 : ℝ) * Δ) (eps / (6 * hB))
        ≤ ((1 / 4 : ℝ) * xi) * min ((4 / 5 : ℝ) * Δ) (eps / (6 * hB)) := by
              gcongr
    _ ≤ ((1 / 4 : ℝ) * xi) * min DeltaBar (xi / (2 * Bnorm)) := by
          gcongr

/-- Helper for Chapter13 Corollary 13.6.5: the `δ₁ ‖d_k‖ ‖c_k‖` cross term is absorbed by the
same source min-expression once `δ₃` is chosen uniformly small. -/
private lemma crossTermBoundOfSmallResidual
    {eps M hB delta1 delta3 Delta nd nc : ℝ}
    (heps_nonneg : 0 ≤ eps)
    (hM_pos : 0 < M)
    (hB_pos : 0 < hB)
    (hdelta1_nonneg : 0 ≤ delta1)
    (hDelta_nonneg : 0 ≤ Delta)
    (hDelta_le : Delta ≤ M)
    (hd_nonneg : 0 ≤ nd)
    (hd_le : nd ≤ Delta)
    (hc_nonneg : 0 ≤ nc)
    (hdelta3_nonneg : 0 ≤ delta3)
    (hc_le : nc ≤ delta3 * Delta)
    (hcoeff :
      delta1 * delta3 * M ≤
        (eps / 24 : ℝ) * min (4 / 5 : ℝ) ((eps / (6 * hB)) / M)) :
    delta1 * nd * nc ≤
      (eps / 24 : ℝ) * min ((4 / 5 : ℝ) * Delta) (eps / (6 * hB)) := by
  have hStage :
      delta1 * nd * nc ≤ delta1 * delta3 * M * Delta := by
    -- First absorb `‖d_k‖` by `Δ_k`, then absorb the remaining residual factor by `M`.
    calc
      delta1 * nd * nc ≤ delta1 * Delta * nc := by
            gcongr
      _ ≤ delta1 * Delta * (delta3 * Delta) := by
            gcongr
      _ = delta1 * delta3 * (Delta * Delta) := by ring
      _ ≤ delta1 * delta3 * (M * Delta) := by
            gcongr
      _ = delta1 * delta3 * M * Delta := by ring
  have hCoeffScaled :
      delta1 * delta3 * M * Delta ≤
        ((eps / 24 : ℝ) * min (4 / 5 : ℝ) ((eps / (6 * hB)) / M)) * Delta := by
    gcongr
  have hMinScaled :
      ((eps / 24 : ℝ) * min (4 / 5 : ℝ) ((eps / (6 * hB)) / M)) * Delta ≤
        (eps / 24 : ℝ) * min ((4 / 5 : ℝ) * Delta) (eps / (6 * hB)) := by
    -- This is exactly the scalar min-lower-bound package from `(13.6.41)`.
    have hMin :=
      min_mul_lowerBound
        (M := M)
        (x := Delta)
        (a := (4 / 5 : ℝ))
        (b := eps / (6 * hB))
        hM_pos
        hDelta_nonneg
        hDelta_le
        (by norm_num)
        (by positivity)
    nlinarith [hMin]
  exact le_trans hStage (le_trans hCoeffScaled hMinScaled)

/-- Helper for Chapter13 Corollary 13.6.5: the imported Lemma 13.6.4 lower bound can be
restricted back to the original active stages by zeroing the inactive source data. -/
private lemma predictedReductionLowerBoundAtActiveStage
    (method : @PredictedReductionRun m n)
    (b2 : ℝ)
    (hb2_nonneg : 0 ≤ b2)
    (hSection13325 :
      ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k →
        powellYuanSection13325
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.radius k)
          (method.constraintBound k)
          b2)
    (hSigmaNonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ method.sigmaCandidate k)
    (hMultiplierVariation :
      powellYuanMultiplierVariationBound
        method.multiplier
        method.trialMultiplier
        method.direction)
    (hUniformProduct :
      powellYuanUniformProductBound
        method.constraintJacobian
        method.hessianApproximation) :
    ∃ delta1 : ℝ, 0 < delta1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ¬ method.terminatedAt k →
          (1 / 4 : ℝ) *
                ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
                  method.constraintJacobianAt (method.iterate k), method.direction k]‖ *
                min
                  (Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k),
                    method.direction k])
                  (‖P̄ḡ[method.gradient k, method.hessianApproximation k,
                      method.constraintJacobianAt (method.iterate k), method.direction k]‖ /
                    (2 * ‖method.hessianApproximation k‖)) +
              (method.sigmaCandidate k / 2 : ℝ) *
                  ‖method.constraintResidual k‖ *
                  min
                    ‖method.constraintResidual k‖
                    ((b2 * method.radius k) /
                      ‖(method.constraintJacobianAt (method.iterate k))⁺‖) ≤
            method.predictedReductionCandidate k -
              (method.sigmaCandidate k / 2 : ℝ) *
                powellYuanSigmaUpdateDenominator
                  (method.constraintResidual k)
                  (method.constraintJacobianAt (method.iterate k))
                  (method.direction k) +
              delta1 * ‖method.direction k‖ * ‖method.constraintResidual k‖ := by
  classical
  rw [powellYuanMultiplierVariationBound_iff] at hMultiplierVariation
  rw [powellYuanUniformProductBound_iff] at hUniformProduct
  rcases hMultiplierVariation with ⟨delta2, hdelta2_pos, hdelta2⟩
  rcases hUniformProduct with ⟨eta, heta⟩
  let active : ℕ → Prop := fun j ↦ 1 ≤ j ∧ ¬ method.terminatedAt j
  let Pred : ℕ → ℝ := fun j ↦ if active j then method.predictedReductionCandidate j else 0
  let sigma : ℕ → ℝ := fun j ↦ if active j then method.sigmaCandidate j else 0
  let c : ℕ → EuclideanSpace ℝ (Fin m) := fun j ↦ if active j then method.constraintResidual j else 0
  let x : ℕ → EuclideanSpace ℝ (Fin n) := method.iterate
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ if active j then method.direction j else 0
  let g : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ if active j then method.gradient j else 0
  let lamTrial : ℕ → EuclideanSpace ℝ (Fin m) := fun j ↦
    if active j then method.trialMultiplier j else 0
  let B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun j ↦
    if active j then method.hessianApproximation j else 0
  let Δ : ℕ → ℝ := method.radius
  let jacobian : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ :=
    method.constraintJacobianAt
  have h1362Aux : PowellYuanAssumption1362 x d jacobian B := by
    refine
      { omega := method.assumption1362.omega
        omega_bounded := method.assumption1362.omega_bounded
        omega_convex := method.assumption1362.omega_convex
        omega_closed := method.assumption1362.omega_closed
        iterate_mem_omega := method.assumption1362.iterate_mem_omega
        trialPoint_mem_omega := ?_
        jacobian_fullColumnRank := method.assumption1362.jacobian_fullColumnRank
        matrix_bounded := ?_ }
    · intro k hk
      by_cases hactive : active k
      · -- On active stages the auxiliary run agrees with the original trial point.
        simpa [x, d, active, hactive] using method.assumption1362.trialPoint_mem_omega k hk
      · -- Route correction: inactive stages use the zero direction, so the trial point is `x_k`.
        simpa [x, d, active, hactive] using method.assumption1362.iterate_mem_omega k hk
    · let zeroFn : Fin n → Fin n → ℝ := fun _ _ ↦ 0
      have hsubset :
          Set.range (fun k : ℕ ↦ (fun i j ↦ B (k + 1) i j : Fin n → Fin n → ℝ)) ⊆
            ({zeroFn} ∪
              Set.range
                (fun k : ℕ ↦
                  (fun i j ↦ method.hessianApproximation (k + 1) i j : Fin n → Fin n → ℝ))) := by
        rintro y ⟨k, rfl⟩
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        by_cases hterm : method.terminatedAt (k + 1)
        · left
          ext i j
          simp [zeroFn, B, active, hk1, hterm]
        · right
          exact ⟨k, by ext i j <;> simp [B, active, hk1, hterm]⟩
      exact
        (((Bornology.isBounded_singleton (x := zeroFn)).union
          method.assumption1362.matrix_bounded)).subset hsubset
  have hSigmaAux :
      ∀ k : ℕ, 1 ≤ k → 0 ≤ sigma k := by
    intro k hk
    by_cases hactive : active k
    · -- Active stages inherit the recorded nonnegative penalty parameters.
      simpa [sigma, active, hactive] using hSigmaNonneg k hactive.1
    · simp [sigma, active, hactive]
  have hResidualDecreaseAux :
      ∀ k : ℕ, 1 ≤ k →
        ∃ ξk : ℝ,
          IsCdtSolution
            (B k)
            (g k)
            (jacobian (x k))
            (c k)
            (Δ k)
            ξk
            (d k) ∧
          powellYuanSection13325 (c k) (jacobian (x k)) (Δ k) ξk b2 := by
    intro k hk
    by_cases hactive : active k
    · -- Active stages reuse the recorded Step-2 solution and Section 13.3 branch data.
      refine ⟨method.constraintBound k, ?_⟩
      refine ⟨?_, ?_⟩
      · simpa [B, g, c, Δ, d, jacobian, x, active, hactive,
          method.constraintJacobian_eq_at hactive.1] using
          method.direction_isCdtSolution_at hk hactive.2
      · simpa [c, jacobian, x, Δ, active, hactive, method.constraintJacobian_eq_at hactive.1] using
          hSection13325 k hactive.1 hactive.2
    · refine ⟨0, ?_⟩
      refine ⟨?_, ?_⟩
      · have hΔ_nonneg : 0 ≤ Δ k := (method.radius_pos k hk).le
        -- Inactive stages are forced to the zero-data CDT problem.
        simpa [B, g, c, Δ, d, jacobian, x, active, hactive] using
          zeroData_isCdtSolution
            (A := method.constraintJacobianAt (method.iterate k))
            (Δ := method.radius k)
            hΔ_nonneg
      · -- The Section 13.3 side condition is trivial on zero residual data.
        rw [powellYuanSection13325_iff]
        constructor
        · intro _
          rfl
        · intro _
          simp [c, jacobian, x, active, hactive]
  have hPredAux :
      ∀ k : ℕ, 1 ≤ k →
        Pred k =
          powellYuanPredictedReduction
            (g k)
            (B k)
            (jacobian (x k))
            (c k)
            (powellYuanStageMultiplier
              (g k)
              (B k)
              (jacobian (x k))
              (d k))
            (lamTrial k)
            (sigma k)
            (d k)
            (powellYuanHatDirection
              (P̄[jacobian (x k)])
              (d k)) := by
    intro k hk
    by_cases hactive : active k
    · -- Active stages normalize the recorded candidate reduction to the canonical source formula.
      simpa [Pred, g, B, jacobian, x, c, lamTrial, sigma, d, active, hactive] using
        predictedReductionCandidate_eq_sourceFormula method k hactive.1 hactive.2
    · -- Inactive stages were zeroed precisely so the source formula also becomes zero.
      simp [Pred, g, B, jacobian, x, c, lamTrial, sigma, d, active, hactive,
        powellYuanPredictedReduction_eq, powellYuanStageMultiplier_eq,
        powellYuanBarGradient_eq, powellYuanHatDirection_eq, powellYuanProjector_eq]
  have hMultiplierVariationAux :
      powellYuanMultiplierVariationBound
        (fun k ↦
          powellYuanStageMultiplier
            (g k)
            (B k)
            (jacobian (x k))
            (d k))
        lamTrial
        d := by
    rw [powellYuanMultiplierVariationBound_iff]
    refine ⟨delta2, hdelta2_pos, ?_⟩
    intro k
    by_cases hactive : active k
    · have hk : 1 ≤ k := hactive.1
      -- Active stages identify the auxiliary stage multiplier with the recorded multiplier.
      simpa [g, B, jacobian, x, d, lamTrial, active, hactive, method.constraintJacobian_eq_at hk,
        method.multiplier_eq_stageMultiplier k hk] using hdelta2 k
    · simp [g, B, jacobian, x, d, lamTrial, active, hactive,
        powellYuanStageMultiplier_eq, powellYuanBarGradient_eq]
  have hUniformProductAux :
      powellYuanUniformProductBound (jacobian ∘ x) B := by
    rw [powellYuanUniformProductBound_iff]
    refine ⟨max eta 0, ?_⟩
    intro k
    by_cases hactive : active k
    · have hk : 1 ≤ k := hactive.1
      have hbase :
          ‖((jacobian ∘ x) k)⁺‖ * ‖B k‖ ≤
            eta := by
        simpa [B, jacobian, x, active, hactive, method.constraintJacobian_eq_at hk] using heta k
      exact le_trans hbase (le_max_left eta 0)
    · simp [B, jacobian, x, active, hactive]
  rcases
      powellYuanPredictedReductionLowerBound
        Pred
        sigma
        c
        jacobian
        x
        d
        g
        lamTrial
        B
        Δ
        b2
        h1362Aux
        hb2_nonneg
        hSigmaAux
        hResidualDecreaseAux
        hPredAux
        hMultiplierVariationAux
        hUniformProductAux with
    ⟨delta1, hdelta1_pos, hdelta1⟩
  refine ⟨delta1, hdelta1_pos, ?_⟩
  intro k hk hNotTerm
  have hactive : active k := ⟨hk, hNotTerm⟩
  -- The active-stage auxiliary conclusion is exactly the original recorded inequality.
  simpa [Pred, sigma, c, jacobian, x, d, g, lamTrial, B, Δ, active, hactive] using
    hdelta1 k hk

/-- Helper for Chapter13 Corollary 13.6.5: in the zero-Hessian branch, the direct
projected-gradient decrease and the multiplier-variation bound already dominate the target
stagewise lower bound. -/
private lemma zeroHessianBranchPredictedReductionLowerBound
    (method : @PredictedReductionRun m n)
    {delta2 delta4 b2 : ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hNotTerm : ¬ method.terminatedAt k)
    (hb2_nonneg : 0 ≤ b2)
    (hSection13325_k :
      powellYuanSection13325
        (method.constraintResidual k)
        (method.constraintJacobian k)
        (method.radius k)
        (method.constraintBound k)
        b2)
    (hSigmaNonneg_k : 0 ≤ method.sigmaCandidate k)
    (hLamVariation :
      ‖method.trialMultiplier k -
          powellYuanStageMultiplier
            (method.gradient k)
            (method.hessianApproximation k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k)‖ ≤
        delta2 * ‖method.direction k‖)
    (hZeroBudget :
      delta4 * method.radius k + delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
        -inner ℝ
          (method.gradient k -
            Matrix.toEuclideanLin
              (method.constraintJacobianAt (method.iterate k))
              (powellYuanStageMultiplier
                (method.gradient k)
                (0 : Matrix (Fin n) (Fin n) ℝ)
                (method.constraintJacobianAt (method.iterate k))
                (method.direction k)))
          (method.direction k))
    (hBk0 : ‖method.hessianApproximation k‖ = 0) :
    (method.sigmaCandidate k / 2 : ℝ) *
        powellYuanSigmaUpdateDenominator
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k) +
      delta4 * method.radius k ≤
        method.predictedReductionCandidate k := by
  rw [method.constraintJacobian_eq_at hk]
  have hBzero : method.hessianApproximation k = 0 := by
    exact norm_eq_zero.mp hBk0
  have hSubproblem := method.direction_subproblem_at hk hNotTerm
  have hRank : Matrix.rank (method.constraintJacobian k) = m := by
    -- Assumption 13.6.2 supplies full column rank at every active stage.
    simpa [method.constraintJacobian_eq_at hk] using
      method.assumption1362.jacobian_fullColumnRank
        (method.iterate k)
        (method.assumption1362.iterate_mem_omega k hk)
  have hResidualNormLe :
      ‖cdtConstraintResidual
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k)‖ ≤
        ‖method.constraintResidual k‖ := by
    -- The Section 13.3 branch hypothesis turns the Step-2 feasibility bound into the required
    -- residual monotonicity.
    exact
      constraintResidualNorm_le_constraintResidual_of_section13325
        (c := method.constraintResidual k)
        (A := method.constraintJacobian k)
        (d := method.direction k)
        (Δ := method.radius k)
        (ξ := method.constraintBound k)
        (b2 := b2)
        hb2_nonneg
        (method.radius_pos k hk).le
        hRank
        hSection13325_k
        hSubproblem.2.1
  have hZeroLamVariation :
      ‖method.trialMultiplier k -
          powellYuanStageMultiplier
            (method.gradient k)
            (0 : Matrix (Fin n) (Fin n) ℝ)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k)‖ ≤
        delta2 * ‖method.direction k‖ := by
    -- In the zero-Hessian branch, the recorded stage multiplier is the zero-curvature one.
    simpa [hBzero] using hLamVariation
  have hMultiplierLower :
      -(delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖) ≤
        inner ℝ
          (method.trialMultiplier k -
            powellYuanStageMultiplier
              (method.gradient k)
              (0 : Matrix (Fin n) (Fin n) ℝ)
              (method.constraintJacobianAt (method.iterate k))
              (method.direction k))
          (method.constraintResidual k +
            (1 / 2 : ℝ) •
              Matrix.toEuclideanLin
                (method.constraintJacobianAt (method.iterate k)).transpose
                (method.direction k)) := by
    -- Package the midpoint multiplier contribution into one reusable scalar inequality.
    simpa [method.constraintJacobian_eq_at hk] using
      midpointMultiplierVariationLowerBound
        (delta2 := delta2)
        (lamTrial := method.trialMultiplier k)
        (lamStage :=
          powellYuanStageMultiplier
            (method.gradient k)
            (0 : Matrix (Fin n) (Fin n) ℝ)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k))
        (c := method.constraintResidual k)
        (A := method.constraintJacobian k)
        (d := method.direction k)
        hZeroLamVariation
        hResidualNormLe
  have hSigmaDenominator_nonneg :
      0 ≤
        powellYuanSigmaUpdateDenominator
          (method.constraintResidual k)
          (method.constraintJacobianAt (method.iterate k))
          (method.direction k) := by
    -- The denominator is nonnegative because the trial residual norm does not exceed `‖c_k‖`.
    rw [powellYuanSigmaUpdateDenominator_eq]
    have hResidualNormLe' :
        ‖cdtConstraintResidual
            (method.constraintResidual k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k)‖ ≤
          ‖method.constraintResidual k‖ := by
      simpa [method.constraintJacobian_eq_at hk] using hResidualNormLe
    have hResidualSq :
        ‖cdtConstraintResidual
            (method.constraintResidual k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k)‖ ^ (2 : ℕ) ≤
          ‖method.constraintResidual k‖ ^ (2 : ℕ) := by
      nlinarith [hResidualNormLe', norm_nonneg (method.constraintResidual k),
        norm_nonneg
          (cdtConstraintResidual
            (method.constraintResidual k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k))]
    linarith
  have hSigmaLower :
      (method.sigmaCandidate k / 2 : ℝ) *
          powellYuanSigmaUpdateDenominator
            (method.constraintResidual k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k) ≤
        method.sigmaCandidate k *
          powellYuanSigmaUpdateDenominator
            (method.constraintResidual k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k) := by
    -- The target only uses half of the available sigma denominator term.
    nlinarith [hSigmaNonneg_k, hSigmaDenominator_nonneg]
  -- Rewrite the candidate reduction once into the zero-curvature source normal form.
  rw [predictedReductionCandidate_eq_sourceFormula method k hk hNotTerm]
  simp only [powellYuanPredictedReduction_eq, hBzero, map_zero, LinearMap.zero_apply,
    inner_zero_right, mul_zero, add_zero]
  rw [powellYuanSigmaUpdateDenominator_eq] at hSigmaLower ⊢
  linarith only [hZeroBudget,hMultiplierLower,hSigmaLower]

/-- Helper for Chapter13 Corollary 13.6.5: in the positive-curvature branch, the imported
Lemma 13.6.4 lower bound and the source min-expression comparisons already imply the target
stagewise inequality. -/
private lemma positiveHessianBranchPredictedReductionLowerBound
    (method : @PredictedReductionRun m n)
    {delta1 delta4 b2 hB : ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hNotTerm : ¬ method.terminatedAt k)
    (hb2_nonneg : 0 ≤ b2)
    (hSigmaNonneg_k : 0 ≤ method.sigmaCandidate k)
    (hhB_k : ‖method.hessianApproximation k‖ ≤ hB)
    (hB_pos : 0 < hB)
    (hBk : ‖method.hessianApproximation k‖ ≠ 0)
    (hProjectedGradient :
      method.tolerance / 3 ≤
        ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
          method.constraintJacobianAt (method.iterate k), method.direction k]‖)
    (hReducedRadius :
      (4 / 5 : ℝ) * method.radius k ≤
        Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k), method.direction k])
    (hCrossTerm :
      delta1 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
        (method.tolerance / 24 : ℝ) *
          min ((4 / 5 : ℝ) * method.radius k) (method.tolerance / (6 * hB)))
    (hDelta4Radius :
      delta4 * method.radius k ≤
        (method.tolerance / 24 : ℝ) *
          min ((4 / 5 : ℝ) * method.radius k) (method.tolerance / (6 * hB)))
    (hStageLower :
      (1 / 4 : ℝ) *
            ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
              method.constraintJacobianAt (method.iterate k), method.direction k]‖ *
            min
              (Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k),
                method.direction k])
              (‖P̄ḡ[method.gradient k, method.hessianApproximation k,
                  method.constraintJacobianAt (method.iterate k), method.direction k]‖ /
                (2 * ‖method.hessianApproximation k‖)) +
          (method.sigmaCandidate k / 2 : ℝ) *
              ‖method.constraintResidual k‖ *
              min
                ‖method.constraintResidual k‖
                ((b2 * method.radius k) /
                  ‖(method.constraintJacobianAt (method.iterate k))⁺‖) ≤
        method.predictedReductionCandidate k -
          (method.sigmaCandidate k / 2 : ℝ) *
            powellYuanSigmaUpdateDenominator
              (method.constraintResidual k)
              (method.constraintJacobianAt (method.iterate k))
              (method.direction k) +
          delta1 * ‖method.direction k‖ * ‖method.constraintResidual k‖) :
    (method.sigmaCandidate k / 2 : ℝ) *
        powellYuanSigmaUpdateDenominator
          (method.constraintResidual k)
          (method.constraintJacobian k)
          (method.direction k) +
      delta4 * method.radius k ≤
        method.predictedReductionCandidate k := by
  rw [method.constraintJacobian_eq_at hk]
  have hBnorm_pos : 0 < ‖method.hessianApproximation k‖ := by
    -- The positive branch records that the stage Hessian norm is strictly positive.
    exact lt_of_le_of_ne (norm_nonneg _) hBk.symm
  have hCoreLower :
      (method.tolerance / 12 : ℝ) *
          min ((4 / 5 : ℝ) * method.radius k) (method.tolerance / (6 * hB)) ≤
        (1 / 4 : ℝ) *
          ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
              method.constraintJacobianAt (method.iterate k), method.direction k]‖ *
          min
            (Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k),
              method.direction k])
            (‖P̄ḡ[method.gradient k, method.hessianApproximation k,
                method.constraintJacobianAt (method.iterate k), method.direction k]‖ /
              (2 * ‖method.hessianApproximation k‖)) := by
    -- Compare the corollary source min-expression with the positive-curvature core term.
    exact
      projectedCoreLowerBoundOfPositiveHessianNorm
        (eps := method.tolerance)
        (Δ := method.radius k)
        (hB := hB)
        (Bnorm := ‖method.hessianApproximation k‖)
        (xi := ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
          method.constraintJacobianAt (method.iterate k), method.direction k]‖)
        (DeltaBar := Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k),
          method.direction k])
        method.tolerance_pos.le
        (method.radius_pos k hk).le
        hB_pos
        hBnorm_pos
        hhB_k
        hProjectedGradient
        hReducedRadius
  have hBudget :
      delta4 * method.radius k + delta1 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
        (1 / 4 : ℝ) *
          ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
              method.constraintJacobianAt (method.iterate k), method.direction k]‖ *
          min
            (Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k),
              method.direction k])
            (‖P̄ḡ[method.gradient k, method.hessianApproximation k,
                method.constraintJacobianAt (method.iterate k), method.direction k]‖ /
              (2 * ‖method.hessianApproximation k‖)) := by
    -- The projected-core term pays for both the explicit `δ₄ Δ_k` term and the absorbed
    -- `δ₁ ‖d_k‖ ‖c_k‖` cross term.
    nlinarith [hCoreLower, hCrossTerm, hDelta4Radius]
  have hSigmaTerm_nonneg :
      0 ≤
        (method.sigmaCandidate k / 2 : ℝ) *
          ‖method.constraintResidual k‖ *
          min
            ‖method.constraintResidual k‖
            ((b2 * method.radius k) /
              ‖(method.constraintJacobianAt (method.iterate k))⁺‖) := by
    -- The remaining sigma term from Lemma 13.6.4 is nonnegative.
    have hMin_nonneg :
        0 ≤
          min
            ‖method.constraintResidual k‖
            ((b2 * method.radius k) /
              ‖(method.constraintJacobianAt (method.iterate k))⁺‖) := by
      refine le_min (norm_nonneg _) ?_
      exact
        div_nonneg
          (mul_nonneg hb2_nonneg (method.radius_pos k hk).le)
          (norm_nonneg _)
    have hSigmaHalf_nonneg : 0 ≤ (method.sigmaCandidate k / 2 : ℝ) := by
      nlinarith [hSigmaNonneg_k]
    exact mul_nonneg (mul_nonneg hSigmaHalf_nonneg (norm_nonneg _)) hMin_nonneg
  nlinarith [hStageLower, hBudget, hSigmaTerm_nonneg]

set_option maxHeartbeats 550000 in
/-- Private bridge for the proof route of the small-residual predicted-reduction corollary: once
the quantitative context used between `(13.6.34)` and `(13.6.41)` is supplied explicitly,
including the separate pseudoinverse bound needed for `(13.6.39)`, the recorded Step-3
quantities satisfy the lower bound `(13.6.32)` on indices obeying `(13.6.31)`. -/
private theorem predictedReductionLowerBound_ofContext
    (method : @PredictedReductionRun m n)
    (hLowerBoundContext :
      HasCorollary1365LowerBoundContext method.toPowellYuanTrustRegionMethod) :
    ∃ delta3 delta4 : ℝ,
      0 < delta3 ∧
        0 < delta4 ∧
          ∀ k : ℕ, 1 ≤ k →
            ¬ method.terminatedAt k →
            ‖method.constraintResidual k‖ ≤ delta3 * method.radius k →
              (method.sigmaCandidate k / 2 : ℝ) *
                  powellYuanSigmaUpdateDenominator
                    (method.constraintResidual k)
                    (method.constraintJacobian k)
                    (method.direction k) +
                delta4 * method.radius k ≤
                  method.predictedReductionCandidate k := by
  rcases hLowerBoundContext with
    ⟨⟨radiusBound, hRadiusBound⟩, ⟨pseudoinverseBound, hPseudoinverseBound⟩,
      b2, hb2_nonneg, hSection13325, hSigmaNonneg, hMultiplierVariation, hUniformProduct⟩
  have hMultiplierVariationRaw := hMultiplierVariation
  rw [powellYuanMultiplierVariationBound_iff] at hMultiplierVariationRaw
  rcases hMultiplierVariationRaw with ⟨delta2, hdelta2_pos, hdelta2⟩
  rcases predictedReductionLowerBoundAtActiveStage
      method
      b2
      hb2_nonneg
      hSection13325
      hSigmaNonneg
      hMultiplierVariation
      hUniformProduct with
    ⟨delta1, hdelta1_pos, hdelta1⟩
  rw [powellYuanUniformProductBound_iff] at hUniformProduct
  rcases hUniformProduct with ⟨etaRaw, hetaRaw⟩
  rcases hessianApproximationNormBound_of_assumption1362 method.toPowellYuanTrustRegionMethod method.assumption1362 with
    ⟨hB, hB_pos, hhB⟩
  let M : ℝ := max radiusBound 1
  let aPlus : ℝ := max pseudoinverseBound 1
  let eta : ℝ := max etaRaw 1
  let delta4 : ℝ :=
    (method.tolerance / 24 : ℝ) *
      min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M)
  let d3a : ℝ :=
    (method.tolerance / (3 * M)) * min 1 (1 / (2 * eta))
  let d3b : ℝ := 3 / (10 * aPlus)
  let d3cPos : ℝ := delta4 / (delta1 * M)
  let d3cZero : ℝ := delta4 / (delta2 * M)
  let delta3 : ℝ := min d3a (min d3b (min d3cPos d3cZero))
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have haPlus_pos : 0 < aPlus := by
    dsimp [aPlus]
    positivity
  have heta_pos : 0 < eta := by
    dsimp [eta]
    positivity
  have hdelta4_pos : 0 < delta4 := by
    -- Both scalar factors in the source linear lower bound are strictly positive.
    have hmin_pos :
        0 < min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M) := by
      refine lt_min (by norm_num) ?_
      exact div_pos (div_pos method.tolerance_pos (by positivity)) hM_pos
    dsimp [delta4]
    nlinarith [method.tolerance_pos, hmin_pos]
  have hd3a_pos : 0 < d3a := by
    -- The projected-gradient threshold uses only positive surrogates.
    have hmin_pos : 0 < min (1 : ℝ) (1 / (2 * eta)) := by
      refine lt_min (by norm_num) ?_
      positivity
    dsimp [d3a]
    exact mul_pos (div_pos method.tolerance_pos (by positivity)) hmin_pos
  have hd3b_pos : 0 < d3b := by
    dsimp [d3b]
    positivity
  have hd3cPos_pos : 0 < d3cPos := by
    -- The positive-curvature cross-term threshold is positive because `δ₁`, `M`, and `δ₄` are.
    dsimp [d3cPos]
    positivity
  have hd3cZero_pos : 0 < d3cZero := by
    -- The zero-curvature multiplier threshold is positive because `δ₂`, `M`, and `δ₄` are.
    dsimp [d3cZero]
    positivity
  have hdelta3_pos : 0 < delta3 := by
    -- The chosen `δ₃` is the minimum of the active-stage and zero-curvature source thresholds.
    dsimp [delta3]
    exact lt_min hd3a_pos (lt_min hd3b_pos (lt_min hd3cPos_pos hd3cZero_pos))
  refine ⟨delta3, delta4, hdelta3_pos, hdelta4_pos, ?_⟩
  intro k hk hNotTerm hSmallResidual
  have hRadius_k : method.radius k ≤ M := by
    -- The local radius bound is compared against the positive surrogate `M`.
    exact le_trans (hRadiusBound k hk) (le_max_left _ _)
  have hPseudoinverse_k :
      ‖(method.constraintJacobian k)⁺‖ ≤ aPlus := by
    -- The pseudoinverse bound is likewise normalized through the surrogate `aPlus`.
    exact le_trans (hPseudoinverseBound k hk) (le_max_left _ _)
  have hProduct_k :
      ‖(method.constraintJacobian k)⁺‖ * ‖method.hessianApproximation k‖ ≤ eta := by
    -- The product bound is compared against the positive surrogate `eta`.
    exact le_trans (hetaRaw k) (le_max_left _ _)
  have hdelta3_d3a : delta3 ≤ d3a := by
    -- The first component of `δ₃` is the projected-gradient threshold.
    exact le_trans (min_le_left _ _) le_rfl
  have hdelta3_d3b : delta3 ≤ d3b := by
    -- The second component of `δ₃` is the reduced-radius threshold.
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hdelta3_d3cPos : delta3 ≤ d3cPos := by
    -- The third component of `δ₃` keeps the positive-curvature cross term absorbable.
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hdelta3_d3cZero : delta3 ≤ d3cZero := by
    -- The fourth component of `δ₃` absorbs the zero-curvature multiplier term directly.
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hProjectedGradient :
      method.tolerance / 3 ≤
        ‖P̄ḡ[method.gradient k, method.hessianApproximation k,
          method.constraintJacobianAt (method.iterate k), method.direction k]‖ := by
    -- This is the source `(13.6.33)`-`(13.6.37)` package.
    exact
      projectedBarGradientLowerBoundOfSmallConstraintResidual
        method
        b2
        hb2_nonneg
        hSection13325
        hM_pos
        heta_pos
        hk
        hNotTerm
        hRadius_k
        hProduct_k
        hSmallResidual
        hdelta3_d3a
  have hReducedRadius :
      (4 / 5 : ℝ) * method.radius k ≤
        Δ̄[method.radius k, method.constraintJacobianAt (method.iterate k), method.direction k] := by
    -- This is the source `(13.6.39)` radius bridge.
    exact
      reducedTrustRegionRadiusLowerBoundOfSmallConstraintResidual
        method
        b2
        hb2_nonneg
        hSection13325
        haPlus_pos
        hk
        hNotTerm
        hPseudoinverse_k
        hSmallResidual
        hdelta3_d3b
  have hStepNorm := method.direction_subproblem_at hk hNotTerm
  have hCrossCoeff :
      delta1 * delta3 * M ≤
        (method.tolerance / 24 : ℝ) *
          min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M) := by
    -- The third threshold in `δ₃` records the exact source cross-term coefficient.
    calc
      delta1 * delta3 * M ≤ delta1 * d3cPos * M := by
            gcongr
      _ = delta4 := by
            dsimp [d3cPos]
            field_simp [hdelta1_pos.ne', hM_pos.ne']
      _ = (method.tolerance / 24 : ℝ) *
            min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M) := by
            rfl
  have hZeroCrossCoeff : delta2 * delta3 * M ≤ delta4 := by
    -- The extra `δ₃` component is reserved for the zero-Hessian multiplier term.
    calc
      delta2 * delta3 * M ≤ delta2 * d3cZero * M := by
            gcongr
      _ = delta4 := by
            dsimp [d3cZero]
            field_simp [hdelta2_pos.ne', hM_pos.ne']
  have hCrossTerm :
      delta1 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
        (method.tolerance / 24 : ℝ) *
          min ((4 / 5 : ℝ) * method.radius k) (method.tolerance / (6 * hB)) := by
    -- Package `(13.6.41)` once before the branch split.
    exact
      crossTermBoundOfSmallResidual
        (eps := method.tolerance)
        (M := M)
        (hB := hB)
        (delta1 := delta1)
        (delta3 := delta3)
        method.tolerance_pos.le
        hM_pos
        hB_pos
        hdelta1_pos.le
        (Delta := method.radius k)
        (nd := ‖method.direction k‖)
        (nc := ‖method.constraintResidual k‖)
        (method.radius_pos k hk).le
        hRadius_k
        (norm_nonneg _)
        hStepNorm.1
        (norm_nonneg _)
        hdelta3_pos.le
        hSmallResidual
        hCrossCoeff
  have hDelta4Radius :
      delta4 * method.radius k ≤
        (method.tolerance / 24 : ℝ) *
          min ((4 / 5 : ℝ) * method.radius k) (method.tolerance / (6 * hB)) := by
    -- Convert the source scalar coefficient `δ₄` back to the stagewise min-expression.
    have hMin :=
      min_mul_lowerBound
        (M := M)
        (x := method.radius k)
        (a := (4 / 5 : ℝ))
        (b := method.tolerance / (6 * hB))
        hM_pos
        (method.radius_pos k hk).le
        hRadius_k
        (by norm_num)
        (by
          exact div_nonneg
            method.tolerance_pos.le
            (mul_nonneg (by norm_num) hB_pos.le))
    calc
      delta4 * method.radius k
          = (method.tolerance / 24 : ℝ) *
              (min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M) * method.radius k) := by
                dsimp [delta4]
                ring
      _ ≤ (method.tolerance / 24 : ℝ) *
            min ((4 / 5 : ℝ) * method.radius k) (method.tolerance / (6 * hB)) := by
              have hScaleNonneg : 0 ≤ method.tolerance / 24 := by
                nlinarith [method.tolerance_pos]
              exact mul_le_mul_of_nonneg_left hMin hScaleNonneg
  have hLamVariation :
      ‖method.trialMultiplier k -
          powellYuanStageMultiplier
            (method.gradient k)
            (method.hessianApproximation k)
            (method.constraintJacobianAt (method.iterate k))
            (method.direction k)‖ ≤
        delta2 * ‖method.direction k‖ := by
    -- Rewrite the recorded multiplier variation into the stage-multiplier spelling used below.
    simpa [norm_sub_rev, method.constraintJacobian_eq_at hk,
      method.multiplier_eq_stageMultiplier k hk] using hdelta2 k
  have hZeroCrossTerm :
      delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
        delta4 * method.radius k := by
    -- The fourth threshold in `δ₃` absorbs the zero-Hessian multiplier loss directly into
    -- `δ₄ Δ_k`.
    have h1 :
        delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
          delta2 * method.radius k * ‖method.constraintResidual k‖ := by
      have hcoeff : 0 ≤ delta2 * ‖method.constraintResidual k‖ := by
        positivity
      calc
        delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖
            = (delta2 * ‖method.constraintResidual k‖) * ‖method.direction k‖ := by ring
        _ ≤ (delta2 * ‖method.constraintResidual k‖) * method.radius k := by
              exact mul_le_mul_of_nonneg_left hStepNorm.1 hcoeff
        _ = delta2 * method.radius k * ‖method.constraintResidual k‖ := by ring
    have h2 :
        delta2 * method.radius k * ‖method.constraintResidual k‖ ≤
          delta2 * method.radius k * (delta3 * method.radius k) := by
      have hcoeff : 0 ≤ delta2 * method.radius k := by
        exact mul_nonneg hdelta2_pos.le (method.radius_pos k hk).le
      calc
        delta2 * method.radius k * ‖method.constraintResidual k‖
            = (delta2 * method.radius k) * ‖method.constraintResidual k‖ := by ring
        _ ≤ (delta2 * method.radius k) * (delta3 * method.radius k) := by
              exact mul_le_mul_of_nonneg_left hSmallResidual hcoeff
        _ = delta2 * method.radius k * (delta3 * method.radius k) := by ring
    have h3 :
        delta2 * method.radius k * (delta3 * method.radius k) ≤
          (delta2 * delta3 * M) * method.radius k := by
      have hcoeff : 0 ≤ delta2 * delta3 * method.radius k := by
        exact mul_nonneg (mul_nonneg hdelta2_pos.le hdelta3_pos.le) (method.radius_pos k hk).le
      calc
        delta2 * method.radius k * (delta3 * method.radius k)
            = (delta2 * delta3 * method.radius k) * method.radius k := by ring
        _ ≤ (delta2 * delta3 * method.radius k) * M := by
              exact mul_le_mul_of_nonneg_left hRadius_k hcoeff
        _ = (delta2 * delta3 * M) * method.radius k := by ring
    have h4 :
        (delta2 * delta3 * M) * method.radius k ≤ delta4 * method.radius k := by
      exact mul_le_mul_of_nonneg_right hZeroCrossCoeff (method.radius_pos k hk).le
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  by_cases hBk0 : ‖method.hessianApproximation k‖ = 0
  · have hBzero : method.hessianApproximation k = 0 := by
      exact norm_eq_zero.mp hBk0
    have hZeroSolution :
        IsCdtSolution
          (0 : Matrix (Fin n) (Fin n) ℝ)
          (method.gradient k)
          (method.constraintJacobianAt (method.iterate k))
          (method.constraintResidual k)
          (method.radius k)
          (method.constraintBound k)
          (method.direction k) := by
      -- Route correction: the zero-Hessian branch should use the specialized Step-2 comparison
      -- with `B_k = 0`, rather than the positive-curvature min-expression.
      simpa [hBzero, method.constraintJacobian_eq_at hk] using
        method.direction_isCdtSolution_at hk hNotTerm
    have hProjectedGradientZero :
        method.tolerance / 3 ≤
          ‖Matrix.toEuclideanLin
              (P̄[method.constraintJacobianAt (method.iterate k)])
              (method.gradient k)‖ := by
      -- When `B_k = 0`, the projected shifted gradient reduces to the plain projected gradient.
      simpa [powellYuanProjectedBarGradient_eq, powellYuanBarGradient_eq, hBzero] using
        hProjectedGradient
    have hZeroCore :
        ((4 / 5 : ℝ) * method.radius k) *
            ‖Matrix.toEuclideanLin
                (P̄[method.constraintJacobianAt (method.iterate k)])
                (method.gradient k)‖ ≤
          -inner ℝ
            (method.gradient k -
              Matrix.toEuclideanLin
                (method.constraintJacobianAt (method.iterate k))
                (powellYuanStageMultiplier
                  (method.gradient k)
                  (0 : Matrix (Fin n) (Fin n) ℝ)
                  (method.constraintJacobianAt (method.iterate k))
                  (method.direction k)))
            (method.direction k) := by
      -- Compare the zero-curvature Step-2 solution against the negative projected-gradient
      -- trial at radius `(4 / 5) Δ_k`.
      simpa [hBzero] using
        zeroHessianProjectedGradientCoreLowerBound
          (g := method.gradient k)
          (A := method.constraintJacobianAt (method.iterate k))
          (c := method.constraintResidual k)
          (Δ := method.radius k)
          (ξ := method.constraintBound k)
          (d := method.direction k)
          hZeroSolution
          (t := (4 / 5 : ℝ) * method.radius k)
          (by nlinarith [method.radius_pos k hk])
          hReducedRadius
    have hZeroCoreTol :
        ((4 / 5 : ℝ) * method.radius k) * (method.tolerance / 3) ≤
          -inner ℝ
            (method.gradient k -
              Matrix.toEuclideanLin
                (method.constraintJacobianAt (method.iterate k))
                (powellYuanStageMultiplier
                  (method.gradient k)
                  (0 : Matrix (Fin n) (Fin n) ℝ)
                  (method.constraintJacobianAt (method.iterate k))
                  (method.direction k)))
            (method.direction k) := by
      -- Insert the `ε / 3` lower bound for the projected gradient into the trial comparison.
      have hScale :
          ((4 / 5 : ℝ) * method.radius k) * (method.tolerance / 3) ≤
            ((4 / 5 : ℝ) * method.radius k) *
              ‖Matrix.toEuclideanLin
                  (P̄[method.constraintJacobianAt (method.iterate k)])
                  (method.gradient k)‖ := by
        exact
          mul_le_mul_of_nonneg_left
            hProjectedGradientZero
            (by nlinarith [method.radius_pos k hk])
      exact le_trans hScale hZeroCore
    have hTwoDelta4 :
        2 * delta4 * method.radius k ≤
          ((4 / 5 : ℝ) * method.radius k) * (method.tolerance / 3) := by
      -- The explicit `δ₄` choice is much smaller than the projected-gradient core available in
      -- the zero-curvature branch.
      calc
        2 * delta4 * method.radius k
            = ((method.tolerance / 12 : ℝ) *
                min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M)) *
                method.radius k := by
                  dsimp [delta4]
                  ring
        _ ≤ ((method.tolerance / 12 : ℝ) * (4 / 5 : ℝ)) * method.radius k := by
              have hmin : min (4 / 5 : ℝ) ((method.tolerance / (6 * hB)) / M) ≤ (4 / 5 : ℝ) :=
                min_le_left _ _
              have hcoeff_nonneg : 0 ≤ (method.tolerance / 12 : ℝ) * method.radius k := by
                exact
                  mul_nonneg
                    (div_nonneg method.tolerance_pos.le (by norm_num))
                    (method.radius_pos k hk).le
              nlinarith
        _ ≤ ((4 / 5 : ℝ) * method.radius k) * (method.tolerance / 3) := by
              linarith only [mul_nonneg method.tolerance_pos.le (method.radius_pos k hk).le]
    have hZeroBudget :
        delta4 * method.radius k + delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
          -inner ℝ
            (method.gradient k -
              Matrix.toEuclideanLin
                (method.constraintJacobianAt (method.iterate k))
                (powellYuanStageMultiplier
                  (method.gradient k)
                  (0 : Matrix (Fin n) (Fin n) ℝ)
                  (method.constraintJacobianAt (method.iterate k))
                  (method.direction k)))
            (method.direction k) := by
      -- Spend one `δ₄ Δ_k` on the multiplier variation and the second on the explicit corollary
      -- term; the zero-curvature projected trial still dominates both.
      have hBudgetCross :
          delta4 * method.radius k + delta2 * ‖method.direction k‖ * ‖method.constraintResidual k‖ ≤
            2 * delta4 * method.radius k := by
        nlinarith [hZeroCrossTerm]
      linarith [hTwoDelta4, hZeroCoreTol, hBudgetCross]
    exact
      zeroHessianBranchPredictedReductionLowerBound
        method
        hk
        hNotTerm
        hb2_nonneg
        (hSection13325 k hk hNotTerm)
        (hSigmaNonneg k hk)
        hLamVariation
        hZeroBudget
        hBk0
  · -- The positive-curvature branch reuses the imported Lemma 13.6.4 lower bound after
    -- isolating its core min-expression into a dedicated branch helper.
    exact
      positiveHessianBranchPredictedReductionLowerBound
        method
        hk
        hNotTerm
        hb2_nonneg
        (hSigmaNonneg k hk)
        (hhB k hk)
        hB_pos
        hBk0
        hProjectedGradient
        hReducedRadius
        hCrossTerm
        hDelta4Radius
        (hdelta1 k hk hNotTerm)

end PowellYuanTrustRegionMethod

/-- Chapter13 Corollary 13.6.5: for a source-faithful Step-3 run carrying the recorded
quantities `σ_k = method.sigmaCandidate k` and `Pred_k = method.predictedReductionCandidate k`
under Assumption 13.6.2 together with the quantitative context used in `(13.6.34)`-`(13.6.42)`,
there exist positive constants `δ₃` and `δ₄` such that every active book index `k ≥ 1`
satisfying the source small-residual condition `(13.6.31)` also satisfies the source lower
bound `(13.6.32)`.
-/
theorem powellYuanPredictedReductionLowerBound_of_smallConstraintResidual
    (method : @PowellYuanTrustRegionMethod.PredictedReductionRun m n)
    (hLowerBoundContext :
      PowellYuanTrustRegionMethod.HasCorollary1365LowerBoundContext
        method.toPowellYuanTrustRegionMethod) :
    ∃ delta3 delta4 : ℝ,
      0 < delta3 ∧
        0 < delta4 ∧
          ∀ k : ℕ, 1 ≤ k →
            ¬ method.terminatedAt k →
            ‖method.constraintResidual k‖ ≤ delta3 * method.radius k →
              (method.sigmaCandidate k / 2 : ℝ) *
                  powellYuanSigmaUpdateDenominator
                    (method.constraintResidual k)
                    (method.constraintJacobian k)
                    (method.direction k) +
                delta4 * method.radius k ≤
                  method.predictedReductionCandidate k := by
  -- Reuse the theorem-local lower-bound bridge on the lighter public owner.
  simpa using
    PowellYuanTrustRegionMethod.predictedReductionLowerBound_ofContext
      method
      hLowerBoundContext

#print axioms PowellYuanAssumption1362
#print axioms powellYuanHatDirection
#print axioms powellYuanBarGradient
#print axioms powellYuanProjectedBarGradient
#print axioms cdtObjective
#print axioms powellYuanPredictedReduction
#print axioms powellYuanReducedTrustRegionRadius
#print axioms powellYuanPredictedReductionLowerBound_of_smallConstraintResidual

end
