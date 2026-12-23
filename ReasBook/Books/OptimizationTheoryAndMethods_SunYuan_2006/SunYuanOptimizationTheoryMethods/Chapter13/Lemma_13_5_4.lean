/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_2
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_5_4.MultiplierStep

import ReasLib.Analysis.Matrix.ShiftedGramSolve
import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_5_3

open Matrix

noncomputable section

-- Semantic recall: `Theorem_13_5_1` already owns the CDT quadratic model, feasible set,
-- residual threshold, and shifted Hessian on the Euclidean `ℓ2` surface. This lemma stays at the
-- bridge/view layer: it adds only the multiplier-generated step `d(λ, μ)` and the source case
-- split used later by Algorithm 13.5.5.
--
-- Domain-style sampling for this lemma:
-- * primary domain: CDT trust-region subproblems with residual constraints and multiplier
--   characterizations of global solutions;
-- * sampled owner declarations:
--   `IsCdtSolution`, `cdtFeasibleSet`, `cdtConstraintResidual`, and `cdtShiftedHessian` from
--   `Theorem_13_5_1`,
--   `cdtGlobalSolution_iff_exists_optimalityPair_of_posSemidef` from `Corollary_13_5_3`,
--   `IsMinOn` from mathlib;
-- * owner choice:
--   `IsCdtSolution` is the source-facing owner for “feasible and globally minimizing,”
--   while this file remains a bridge/view layer for the labeled source theorem, reusing the
--   item-owned foundation module `Lemma_13_5_4.MultiplierStep` for the explicit step `d(λ, μ)`
--   and the source four-case split;
-- * primitive vs derived split:
--   the primitive data live in the item-owned foundation module,
--   while raw `IsMinOn` plus separate feasibility is derived API and should stay behind
--   `IsCdtSolution`.

section

variable {m n : ℕ}

#print axioms cdtObjective
#print axioms cdtConstraintResidual
#print axioms cdtFeasibleSet
#print axioms cdtShiftedHessian
#print axioms cdtMultiplierStep
#print axioms IsCdtMultiplierCase

/-- Helper for Chapter13 Lemma 13.5.4: positivity of `B` and nonnegative multipliers make the
shifted Hessian `cdtShiftedHessian B A lambdaStar muStar` positive semidefinite. -/
lemma cdtShiftedHessian_posSemidef_of_posDef
    {B : MatrixN n} {A : JacobianMatrix n m} {lambdaStar muStar : ℝ}
    (hB : B.PosDef) (hLambda : 0 ≤ lambdaStar) (hMu : 0 ≤ muStar) :
    (cdtShiftedHessian B A lambdaStar muStar).PosSemidef := by
  -- Assemble the shifted Hessian from the three canonical positive-semidefinite pieces.
  have hI : (1 : MatrixN n).PosSemidef := Matrix.PosSemidef.one
  have hAAT : (A * A.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose A
  simpa [cdtShiftedHessian, add_assoc] using
    (hB.posSemidef.add (hI.smul hLambda)).add (hAAT.smul hMu)

/-- Helper for Chapter13 Lemma 13.5.4: feasibility and trust-region complementarity force either
`lambdaStar = 0` or the trust-region boundary `‖d‖ = Δ`. -/
lemma lambdaZero_or_trustRegionBoundary_of_feasibleOptimality
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {d : StepVector n} {lambdaStar muStar : ℝ}
    (hFeasible : d ∈ cdtFeasibleSet Δ ξ c A)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ d lambdaStar muStar) :
    lambdaStar = 0 ∨ (0 < lambdaStar ∧ ‖d‖ = Δ) := by
  -- Rewrite feasibility once so the complementarity identity can be combined with `nlinarith`.
  rcases (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hFeasible with ⟨hTrust, _⟩
  rcases eq_or_lt_of_le hOptimality.lambda_nonneg with hLambda | hLambda
  · exact Or.inl hLambda.symm
  · right
    refine ⟨hLambda, ?_⟩
    nlinarith [hOptimality.trustRegionComplementarity, hTrust]

/-- Helper for Chapter13 Lemma 13.5.4: feasibility and residual complementarity force either
`muStar = 0` or the residual boundary `‖cdtConstraintResidual c A d‖ = ξ`. -/
lemma muZero_or_residualBoundary_of_feasibleOptimality
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {d : StepVector n} {lambdaStar muStar : ℝ}
    (hFeasible : d ∈ cdtFeasibleSet Δ ξ c A)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ d lambdaStar muStar) :
    muStar = 0 ∨ (0 < muStar ∧ ‖cdtConstraintResidual c A d‖ = ξ) := by
  -- Rewrite feasibility once so the complementarity identity can be combined with `nlinarith`.
  rcases (mem_cdtFeasibleSet_iff Δ ξ c A d).1 hFeasible with ⟨_, hResidual⟩
  rcases eq_or_lt_of_le hOptimality.mu_nonneg with hMu | hMu
  · exact Or.inl hMu.symm
  · right
    refine ⟨hMu, ?_⟩
    nlinarith [hOptimality.residualComplementarity, hResidual]

/-- Chapter13 Lemma 13.5.4: under the section standing assumption `(13.5.10)`, formalized here as
`IsCdtConstraintQualified Δ ξ c A`, and assuming that `B` is positive definite, the explicit step
`d(λ, μ) = cdtMultiplierStep B g A c lambdaStar muStar` from `(13.5.20)` is a solution of the
CDT subproblem `(13.5.1)`-`(13.5.3)` if and only if it is feasible for `(13.5.2)`-`(13.5.3)`
and the same multiplier pair `(lambdaStar, muStar)` lies in one of the four source cases,
formalized by
`IsCdtMultiplierCase A c Δ ξ (cdtMultiplierStep B g A c lambdaStar muStar)
  lambdaStar muStar`.

In this local API, `cdtMultiplierStep` is totalized by matrix inversion on all real pairs.
To model the source's use of the same pair `(lambdaStar, muStar)` as the operative multiplier
pair for that explicit step, this theorem assumes the corresponding same-pair optimality datum
`IsCdtOptimalityPair B g A c Δ ξ (cdtMultiplierStep B g A c lambdaStar muStar)
  lambdaStar muStar`, which packages the required nonnegativity, stationarity, and
complementarity conditions for the fixed pair. -/
theorem cdtMultiplierStep_isCdtSolution_iff_feasible_and_case_of_posDef
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ}
    (hConstraintQualification : IsCdtConstraintQualified Δ ξ c A)
    (hB : B.PosDef)
    (lambdaStar muStar : ℝ)
    (hOptimality :
      IsCdtOptimalityPair
        B g A c Δ ξ (cdtMultiplierStep B g A c lambdaStar muStar) lambdaStar muStar) :
    IsCdtSolution B g A c Δ ξ (cdtMultiplierStep B g A c lambdaStar muStar) ↔
      cdtMultiplierStep B g A c lambdaStar muStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsCdtMultiplierCase
          A c Δ ξ (cdtMultiplierStep B g A c lambdaStar muStar) lambdaStar muStar := by
  let _ := hConstraintQualification
  constructor
  · intro hSolution
    refine ⟨hSolution.1, ?_⟩
    -- Keep the explicit multiplier step opaque and derive the source cases only from feasibility
    -- and the fixed same-pair complementarity data.
    have hLambdaCase :=
      lambdaZero_or_trustRegionBoundary_of_feasibleOptimality
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (d := cdtMultiplierStep B g A c lambdaStar muStar)
        (lambdaStar := lambdaStar) (muStar := muStar) hSolution.1 hOptimality
    have hMuCase :=
      muZero_or_residualBoundary_of_feasibleOptimality
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (d := cdtMultiplierStep B g A c lambdaStar muStar)
        (lambdaStar := lambdaStar) (muStar := muStar) hSolution.1 hOptimality
    rcases hLambdaCase with hLambdaZero | ⟨hLambdaPos, hTrustEq⟩
    · rcases hMuCase with hMuZero | ⟨hMuPos, hResidualEq⟩
      · exact Or.inl ⟨hLambdaZero, hMuZero⟩
      · exact Or.inr <| Or.inr <| Or.inl ⟨hLambdaZero, hMuPos, hResidualEq⟩
    · rcases hMuCase with hMuZero | ⟨hMuPos, hResidualEq⟩
      · exact Or.inr <| Or.inl ⟨hLambdaPos, hMuZero, hTrustEq⟩
      · exact Or.inr <| Or.inr <| Or.inr ⟨hLambdaPos, hMuPos, hTrustEq, hResidualEq⟩
  · rintro ⟨hFeasible, _hCase⟩
    -- Route correction: the backward implication uses Theorem 13.5.2 directly once the shifted
    -- Hessian is known to be positive semidefinite.
    have hPosSemidef :
        (cdtShiftedHessian B A lambdaStar muStar).PosSemidef :=
      cdtShiftedHessian_posSemidef_of_posDef
        (A := A) hB hOptimality.lambda_nonneg hOptimality.mu_nonneg
    exact cdtGlobalSolution_of_optimalityPair_and_posSemidef hFeasible hOptimality hPosSemidef


/-! ## Choosing a multiplier pair

The point `d(λ, μ)` alone does not determine its multipliers. For instance,
when the linear term and the residual are zero, many different pairs give
the zero step. The characterization uses existence of a pair as in the
paragraph following Lemma 13.5.4. Its sufficient direction uses only
feasibility and the four alternatives. -/

variable {B : MatrixN n} {g d : StepVector n} {A : JacobianMatrix n m}
  {c : ConstraintVector m} {Δ ξ t u : ℝ}

/-- The defining linear equation for (13.5.20) is equivalent to the explicit formula. -/
theorem cdtStationary_iff_eq_multiplierStep (hB : B.PosDef) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Matrix.toEuclideanLin (cdtShiftedHessian B A t u) d =
      -(g + u • Matrix.toEuclideanLin A c) ↔
    d = cdtMultiplierStep B g A c t u := by
  have hH : (cdtShiftedHessian B A t u).PosDef := hB.add_scalar_gram A ht hu
  rw [Matrix.toEuclideanLin_eq_iff_eq_inv_apply hH.isUnit, map_neg]
  rfl

/-- The four cases encode the signs and both complementary slackness equations. -/
theorem isCdtMultiplierCase_iff_complementary :
    IsCdtMultiplierCase A c Δ ξ d t u ↔
      0 ≤ t ∧ 0 ≤ u ∧ t * (Δ - ‖d‖) = 0 ∧
        u * (ξ - ‖cdtConstraintResidual c A d‖) = 0 := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨ht, rfl, rfl⟩ | ⟨rfl, hu, rfl⟩ | ⟨ht, hu, rfl, rfl⟩)
    · simp
    · simp [ht.le]
    · simp [hu.le]
    · simp [ht.le, hu.le]
  · rintro ⟨ht, hu, hd, hc⟩
    rcases ht.eq_or_lt with rfl | ht
    · rcases hu.eq_or_lt with rfl | hu
      · exact .inl ⟨rfl, rfl⟩
      exact .inr (.inr (.inl ⟨rfl, hu, (sub_eq_zero.mp
        ((mul_eq_zero.mp hc).resolve_left hu.ne')).symm⟩))
    have hΔ := (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left ht.ne')).symm
    rcases hu.eq_or_lt with rfl | hu
    · exact .inr (.inl ⟨ht, rfl, hΔ⟩)
    exact .inr (.inr (.inr ⟨ht, hu, hΔ, (sub_eq_zero.mp
      ((mul_eq_zero.mp hc).resolve_left hu.ne')).symm⟩))

/-- Recover optimality of the pair from the formula and a case, and conversely. -/
theorem isCdtOptimalityPair_iff_step_and_case (hB : B.PosDef) :
    IsCdtOptimalityPair B g A c Δ ξ d t u ↔
      d = cdtMultiplierStep B g A c t u ∧ IsCdtMultiplierCase A c Δ ξ d t u := by
  rw [isCdtMultiplierCase_iff_complementary]
  constructor
  · intro h
    exact ⟨(cdtStationary_iff_eq_multiplierStep hB h.lambda_nonneg h.mu_nonneg).mp
        h.stationarity, h.lambda_nonneg, h.mu_nonneg, h.trustRegionComplementarity,
        h.residualComplementarity⟩
  · rintro ⟨hd, ht, hu, hΔ, hξ⟩
    exact ⟨ht, hu, (cdtStationary_iff_eq_multiplierStep hB ht hu).mpr hd, hΔ, hξ⟩

/-- Any feasible step of the form (13.5.20) satisfying one of the four
cases is globally optimal. No constraint qualification is needed here. -/
theorem cdtMultiplierStep_isCdtSolution_of_feasible_and_case (hB : B.PosDef)
    (hf : cdtMultiplierStep B g A c t u ∈ cdtFeasibleSet Δ ξ c A)
    (hc : IsCdtMultiplierCase A c Δ ξ (cdtMultiplierStep B g A c t u) t u) :
    IsCdtSolution B g A c Δ ξ (cdtMultiplierStep B g A c t u) := by
  have h := (isCdtOptimalityPair_iff_step_and_case hB).mpr ⟨rfl, hc⟩
  exact cdtGlobalSolution_of_optimalityPair_and_posSemidef hf h
    (cdtShiftedHessian_posSemidef_of_posDef hB h.lambda_nonneg h.mu_nonneg)

/-- Lemma 13.5.4 in the existential form used in the paragraph on page 584. -/
theorem isCdtSolution_iff_exists_multiplierStep_and_case
    (hq : IsCdtConstraintQualified Δ ξ c A) (hB : B.PosDef) :
    IsCdtSolution B g A c Δ ξ d ↔
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        ∃ t u : ℝ, d = cdtMultiplierStep B g A c t u ∧ IsCdtMultiplierCase A c Δ ξ d t u := by
  simp only [cdtGlobalSolution_iff_exists_optimalityPair_of_posSemidef hq hB.posSemidef,
    isCdtOptimalityPair_iff_step_and_case hB]

end
