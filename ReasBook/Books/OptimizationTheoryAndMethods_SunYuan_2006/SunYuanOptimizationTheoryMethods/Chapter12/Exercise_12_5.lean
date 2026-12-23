/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_6_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

section

local notation "Point" => LagrangeNewtonPoint
local notation "Multiplier" => LagrangeNewtonMultiplier

-- Domain-style sampling for this file:
-- * primary domain: concrete equality-constrained SQP, exact-penalty, and second-order
--   correction constructions;
-- * inspected owner declarations:
--   `EqualityConstrainedProblem`,
--   `exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty`,
--   `isSqpSubproblemSolution`,
--   `IsSecondOrderCorrectionSubproblemSolution`;
-- * core/canonical owner: the chapter's equality-constrained problem together with its SQP
--   subproblem and exact-penalty surfaces;
-- * source-facing data kept here: the concrete objective, constraint, path, and explicit
--   Exercise 12.5 step formulas.

/-- The point `x̄ = (cos θ, sin θ)` from Exercise 12.5. -/
def exercise125Point (θ : ℝ) : Point 2 :=
  EuclideanSpace.single 0 (Real.cos θ) + EuclideanSpace.single 1 (Real.sin θ)

/-- The objective `f(x) = -x₁ + 10 * (x₁^2 + x₂^2)` of Exercise 12.5. -/
def exercise125Objective (x : Point 2) : ℝ :=
  -x 0 + 10 * ((x 0) ^ (2 : ℕ) + (x 1) ^ (2 : ℕ))

/-- The equality constraint `c(x) = x₁^2 + x₂^2 - 1` of Exercise 12.5. -/
def exercise125Constraint (x : Point 2) : ℝ :=
  (x 0) ^ (2 : ℕ) + (x 1) ^ (2 : ℕ) - 1

/-- Exercise 12.5 as an equality-constrained problem with objective `exercise125Objective`
and the single equality constraint `exercise125Constraint`. -/
def exercise125Problem : EqualityConstrainedProblem 2 1 where
  objective := exercise125Objective
  constraint := fun _ ↦ exercise125Constraint

/-- The Exercise 12.5 SQP Hessian model `B = I`. -/
def exercise125Hessian : Point 2 →L[ℝ] Point 2 :=
  ContinuousLinearMap.id ℝ (Point 2)

/-- The single-column linearized constraint Jacobian `A(x̄(θ))`, viewed as a continuous linear
map `ℝ → ℝ²`. -/
def exercise125ConstraintJacobian (θ : ℝ) : Multiplier 1 →L[ℝ] Point 2 :=
  ((EuclideanSpace.proj 0 : Multiplier 1 →L[ℝ] ℝ).smulRight
    (gradient exercise125Constraint (exercise125Point θ)))

/-- The unique constraint component of `exercise125Problem` is `exercise125Constraint`. -/
@[simp] theorem exercise125Problem_constraint_apply (x : Point 2) :
    exercise125Problem.constraint 0 x = exercise125Constraint x :=
  rfl

/-- The unique coordinate of `exercise125Problem.constraintVector x` is
`exercise125Constraint x`. -/
@[simp] theorem exercise125Problem_constraintVector_apply (x : Point 2) :
    exercise125Problem.constraintVector x 0 = exercise125Constraint x := by
  exact EqualityConstrainedProblem.constraintVector_apply exercise125Problem x 0

/-- Helper for Chapter12 Exercise 12.5: the `i`-th coordinate projection on `Point 2` has
gradient `eᵢ`. -/
theorem exercise125_hasGradientAtCoordinateProjection (i : Fin 2) (x : Point 2) :
    HasGradientAt (fun y : Point 2 ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  -- Reuse the standard Euclidean coordinate-derivative bridge.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual :
      InnerProductSpace.toDual ℝ (Point 2) (EuclideanSpace.single i (1 : ℝ)) =
        PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  simpa [hdual] using
    (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) x i)

/-- Helper for Chapter12 Exercise 12.5: the Riesz dual of the scaled basis vector `a • eᵢ`
is the scaled coordinate projection. -/
theorem exercise125_toDual_single_eq_smul_proj (i : Fin 2) (a : ℝ) :
    InnerProductSpace.toDual ℝ (Point 2) (EuclideanSpace.single i a) =
      a • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i := by
  -- Compare the two linear functionals on an arbitrary vector.
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Helper for Chapter12 Exercise 12.5: the equality constraint has gradient
`(2 x₁, 2 x₂)`. -/
theorem exercise125Constraint_hasGradientAt (x : Point 2) :
    HasGradientAt exercise125Constraint
      (EuclideanSpace.single 0 (2 * x 0) + EuclideanSpace.single 1 (2 * x 1))
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (exercise125_hasGradientAtCoordinateProjection 0 x).hasFDerivAt
  have h1 := (exercise125_hasGradientAtCoordinateProjection 1 x).hasFDerivAt
  -- Differentiate the coordinate squares and repackage the derivative as the Riesz dual of the
  -- explicit gradient vector.
  refine ((((h0.pow 2).add (h1.pow 2)).const_add (-1 : ℝ)).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  · filter_upwards with y
    simp [exercise125Constraint, sub_eq_add_neg]
    ring

/-- Helper for Chapter12 Exercise 12.5: the constraint gradient simplifies to
`(2 x₁, 2 x₂)`. -/
theorem exercise125Constraint_gradient_eq (x : Point 2) :
    gradient exercise125Constraint x =
      EuclideanSpace.single 0 (2 * x 0) + EuclideanSpace.single 1 (2 * x 1) :=
  (exercise125Constraint_hasGradientAt x).gradient

/-- Helper for Chapter12 Exercise 12.5: the objective has gradient
`(20 x₁ - 1, 20 x₂)`. -/
theorem exercise125Objective_hasGradientAt (x : Point 2) :
    HasGradientAt exercise125Objective
      (EuclideanSpace.single 0 (20 * x 0 - 1) + EuclideanSpace.single 1 (20 * x 1))
      x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (exercise125_hasGradientAtCoordinateProjection 0 x).hasFDerivAt
  have h1 := (exercise125_hasGradientAtCoordinateProjection 1 x).hasFDerivAt
  -- Differentiate the linear term and the quadratic radius term separately.
  refine
    ((h0.neg.add (((h0.pow 2).add (h1.pow 2)).const_mul (10 : ℝ))).congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    ring
  · filter_upwards with y
    simp [exercise125Objective, sub_eq_add_neg]

/-- Helper for Chapter12 Exercise 12.5: the objective gradient simplifies to
`(20 x₁ - 1, 20 x₂)`. -/
theorem exercise125Objective_gradient_eq (x : Point 2) :
    gradient exercise125Objective x =
      EuclideanSpace.single 0 (20 * x 0 - 1) + EuclideanSpace.single 1 (20 * x 1) :=
  (exercise125Objective_hasGradientAt x).gradient

/-- Helper for Chapter12 Exercise 12.5: the point `x̄(θ)` satisfies the circle constraint. -/
theorem exercise125Point_constraint_eq_zero (θ : ℝ) :
    exercise125Constraint (exercise125Point θ) = 0 := by
  -- Substitute the trigonometric point and use `sin² θ + cos² θ = 1`.
  have hcircle : Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp [exercise125Point, exercise125Constraint, hcircle]

/-- The single Exercise 12.5 Jacobian acts by multiplying the constraint gradient with the
unique multiplier coordinate. -/
@[simp] theorem exercise125ConstraintJacobian_apply
    (θ : ℝ) (lam : Multiplier 1) :
    exercise125ConstraintJacobian θ lam =
      lam 0 • gradient exercise125Constraint (exercise125Point θ) :=
  rfl

/-- Helper for Chapter12 Exercise 12.5: the adjoint of the single-constraint Jacobian is the
single-coordinate functional `p ↦ ⟪p, ∇c(x̄(θ))⟫`. -/
theorem exercise125ConstraintJacobian_adjoint_apply (θ : ℝ) (p : Point 2) :
    (exercise125ConstraintJacobian θ).adjoint p =
      EuclideanSpace.single 0
        (inner ℝ p (gradient exercise125Constraint (exercise125Point θ))) := by
  -- Evaluate the unique multiplier coordinate through the adjoint defining identity.
  ext i
  fin_cases i
  simpa [exercise125ConstraintJacobian_apply, EuclideanSpace.inner_single_right, one_smul] using
    (exercise125ConstraintJacobian θ).adjoint_inner_left
      (EuclideanSpace.single 0 (1 : ℝ)) p

/-- Helper for Chapter12 Exercise 12.5: in the one-constraint setting, the canonical
constraint vector is exactly the single coordinate `exercise125Constraint x`. -/
theorem exercise125ConstraintVector_eq_single (x : Point 2) :
    exercise125Problem.constraintVector x =
      EuclideanSpace.single 0 (exercise125Constraint x) := by
  -- Check the unique coordinate of the `Fin 1` vector.
  ext i
  fin_cases i
  simp

/-- For the single Exercise 12.5 equality constraint, the canonical linearized feasibility
predicate reduces to the scalar source equation
`⟪∇ c(x̄(θ)), d⟫ = -c(x̄(θ))`. -/
theorem exercise125LinearizedConstraint_iff
    (θ : ℝ) (cHat : Multiplier 1) (d : Point 2) :
    satisfiesSqpLinearizedConstraints
      (exercise125ConstraintJacobian θ)
      cHat
      d ↔
      inner ℝ (gradient exercise125Constraint (exercise125Point θ)) d = -cHat 0 := by
  -- Rewrite the `Fin 1` adjoint equation to its single scalar coordinate.
  rw [satisfiesSqpLinearizedConstraints_iff, exercise125ConstraintJacobian_adjoint_apply]
  constructor
  · intro h
    have h0 := congrArg (fun v : Multiplier 1 ↦ v 0) h
    simpa using h0
  · intro h
    ext i
    fin_cases i
    simpa using h

/-- For the single Exercise 12.5 equality constraint, the canonical linearized feasibility
predicate reduces to the scalar source equation
`⟪∇ c(x̄(θ)), d⟫ = -c(x̄(θ))`. -/
theorem exercise125SubproblemFeasible_iff (θ : ℝ) (d : Point 2) :
    satisfiesSqpLinearizedConstraints
      (exercise125ConstraintJacobian θ)
      (exercise125Problem.constraintVector (exercise125Point θ))
      d ↔
      inner ℝ (gradient exercise125Constraint (exercise125Point θ)) d =
        -exercise125Constraint (exercise125Point θ) := by
  -- Specialize the single-coordinate bridge to the problem-owned constraint vector.
  simpa using
    (exercise125LinearizedConstraint_iff θ
      (exercise125Problem.constraintVector (exercise125Point θ)) d)

/-- The explicit SQP step `d = (sin^2 θ, -sin θ * cos θ)` obtained from the subproblem with
`B = I`. -/
def exercise125SqpStep (θ : ℝ) : Point 2 :=
  EuclideanSpace.single 0 (Real.sin θ ^ (2 : ℕ)) +
    EuclideanSpace.single 1 (-(Real.sin θ * Real.cos θ))

/-- The trial point `x̄ + d` of Exercise 12.5. -/
def exercise125TrialPoint (θ : ℝ) : Point 2 :=
  exercise125Point θ + exercise125SqpStep θ

/-- The explicit second-order correction step
`d̂ = (-(1 / 2) * cos θ * sin^2 θ, -(1 / 2) * sin^3 θ)`. -/
def exercise125CorrectionStep (θ : ℝ) : Point 2 :=
  EuclideanSpace.single 0 (-((1 / 2 : ℝ) * Real.cos θ * Real.sin θ ^ (2 : ℕ))) +
    EuclideanSpace.single 1 (-((1 / 2 : ℝ) * Real.sin θ ^ (3 : ℕ)))

/-- The corrected trial point `x̄ + d + d̂` of Exercise 12.5. -/
def exercise125CorrectedPoint (θ : ℝ) : Point 2 :=
  exercise125Point θ + exercise125SqpStep θ + exercise125CorrectionStep θ

/-- For the single Exercise 12.5 equality constraint, the chapter exact-penalty owner reduces to
the source scalar formula `f(x) + σ * |c(x)|`. -/
theorem exercise125L1ExactPenalty_eq (σ : ℝ) (x : Point 2) :
    exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ x =
      exercise125Objective x + σ * |exercise125Constraint x| := by
  have hViolation :
      c⁽-⁾[exercise125Problem.toStandardPenaltyProblem] x =
        EuclideanSpace.single 0 (exercise125Constraint x) := by
    -- Collapse the equality-only violation vector to its single coordinate.
    calc
      c⁽-⁾[exercise125Problem.toStandardPenaltyProblem] x =
          exercise125Problem.constraintVector x := by
            simpa using
              (EqualityConstrainedProblem.toStandardPenaltyProblem_constraintViolation
                exercise125Problem x)
      _ = EuclideanSpace.single 0 (exercise125Constraint x) :=
        exercise125ConstraintVector_eq_single x
  -- Once the violation vector is a single coordinate, the `ℓ₁` norm is an absolute value.
  rw [StandardPenaltyProblem.l1ExactPenalty_apply, hViolation,
    _root_.l1Norm_eq_sum_abs, Fin.sum_univ_one]
  simp [exercise125Problem, EqualityConstrainedProblem.toStandardPenaltyProblem]

/-- Helper for Chapter12 Exercise 12.5: the trial point violates the circle constraint by
`sin² θ`. -/
theorem exercise125TrialPoint_constraint_eq (θ : ℝ) :
    exercise125Constraint (exercise125TrialPoint θ) = Real.sin θ ^ (2 : ℕ) := by
  -- Expand the explicit trial point and reduce the scalar remainder with `sin² θ + cos² θ = 1`.
  have hcircle : Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp [exercise125Constraint, exercise125TrialPoint, exercise125Point, exercise125SqpStep,
    pow_two]
  ring_nf
  nlinarith [hcircle]

/-- Helper for Chapter12 Exercise 12.5: the corrected point violates the circle constraint by
`(1 / 4) * sin⁴ θ`. -/
theorem exercise125CorrectedPoint_constraint_eq (θ : ℝ) :
    exercise125Constraint (exercise125CorrectedPoint θ) =
      (1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ) := by
  -- Route correction: the corrected-point violation is a positive quartic remainder, not a
  -- negative one, so we normalize the explicit coordinates directly.
  have hcircle : Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hquartic :
      Real.cos θ ^ (2 : ℕ) * Real.sin θ ^ (4 : ℕ) / 4 +
          Real.sin θ ^ (6 : ℕ) / 4 =
        (1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ) := by
    calc
      Real.cos θ ^ (2 : ℕ) * Real.sin θ ^ (4 : ℕ) / 4 +
          Real.sin θ ^ (6 : ℕ) / 4 =
        ((Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ)) * Real.sin θ ^ (4 : ℕ)) / 4 := by
          ring
      _ = (1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ) := by
        rw [hcircle]
        ring
  simp [exercise125Constraint, exercise125CorrectedPoint, exercise125Point,
    exercise125SqpStep, exercise125CorrectionStep, pow_two]
  ring_nf
  have hbase : -1 + Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 0 := by
    nlinarith [hcircle]
  nlinarith [hbase, hquartic]

/-- Helper for Chapter12 Exercise 12.5: the explicit SQP step satisfies the stationary
multiplier equation for the base quadratic program. -/
theorem exercise125SqpStationarity (θ : ℝ) :
    gradient exercise125Objective (exercise125Point θ) + exercise125SqpStep θ =
      exercise125ConstraintJacobian θ
        (EuclideanSpace.single 0 (10 - Real.cos θ / 2)) := by
  -- Compare the two coordinates separately and reduce the first one with the circle identity.
  ext i
  fin_cases i
  · simp [exercise125ConstraintJacobian_apply, exercise125Objective_gradient_eq,
      exercise125Constraint_gradient_eq, exercise125Point, exercise125SqpStep, pow_two]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp [exercise125ConstraintJacobian_apply, exercise125Objective_gradient_eq,
      exercise125Constraint_gradient_eq, exercise125Point, exercise125SqpStep, pow_two]
    ring

/-- Helper for Chapter12 Exercise 12.5: the explicit correction step satisfies the stationary
multiplier equation for the shifted correction quadratic program. -/
theorem exercise125CorrectionStationarity (θ : ℝ) :
    gradient exercise125Objective (exercise125Point θ) +
        exercise125SqpStep θ + exercise125CorrectionStep θ =
      exercise125ConstraintJacobian θ
        (EuclideanSpace.single 0
          (10 - Real.cos θ / 2 - Real.sin θ ^ (2 : ℕ) / 4)) := by
  -- Compare the two coordinates separately and reduce the first one with the circle identity.
  ext i
  fin_cases i
  · simp [exercise125ConstraintJacobian_apply, exercise125Objective_gradient_eq,
      exercise125Constraint_gradient_eq, exercise125Point, exercise125SqpStep,
      exercise125CorrectionStep, pow_two]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp [exercise125ConstraintJacobian_apply, exercise125Objective_gradient_eq,
      exercise125Constraint_gradient_eq, exercise125Point, exercise125SqpStep,
      exercise125CorrectionStep, pow_two]
    ring

/-- Helper for Chapter12 Exercise 12.5: for the identity Hessian model, perturbing a base step
by `δ` splits the quadratic objective into the base value, the linear residual, and the
quadratic remainder. -/
theorem exercise125IdentityQuadratic_gap (g d δ : Point 2) :
    sqpSubproblemObjective g exercise125Hessian (d + δ) =
      sqpSubproblemObjective g exercise125Hessian d +
        inner ℝ (g + d) δ +
        (1 / 2 : ℝ) * inner ℝ δ δ := by
  -- Expand the identity-Hessian model and merge the mixed terms by symmetry of the real inner
  -- product.
  rw [sqpSubproblemObjective_eq, sqpSubproblemObjective_eq]
  simp [exercise125Hessian, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
  rw [norm_add_sq_real]
  ring

/-- Helper for Chapter12 Exercise 12.5: every competitor differs from the explicit SQP step by
the stationary linear term plus a nonnegative quadratic remainder. -/
theorem exercise125SqpObjective_gap (θ : ℝ) (d' : Point 2) :
    sqpSubproblemObjective
        (gradient exercise125Objective (exercise125Point θ))
        exercise125Hessian
        d' =
      sqpSubproblemObjective
          (gradient exercise125Objective (exercise125Point θ))
          exercise125Hessian
          (exercise125SqpStep θ) +
        inner ℝ
          (gradient exercise125Objective (exercise125Point θ) + exercise125SqpStep θ)
          (d' - exercise125SqpStep θ) +
        (1 / 2 : ℝ) * inner ℝ (d' - exercise125SqpStep θ) (d' - exercise125SqpStep θ) := by
  -- Rewrite the competitor as the explicit step plus its deviation and invoke the identity-model
  -- gap formula.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    exercise125IdentityQuadratic_gap
      (gradient exercise125Objective (exercise125Point θ))
      (exercise125SqpStep θ)
      (d' - exercise125SqpStep θ)

/-- Helper for Chapter12 Exercise 12.5: every correction competitor differs from the explicit
correction step by the stationary linear term plus a nonnegative quadratic remainder. -/
theorem exercise125CorrectionObjective_gap (θ : ℝ) (dHat' : Point 2) :
    secondOrderCorrectionObjective
        (gradient exercise125Objective (exercise125Point θ))
        (exercise125SqpStep θ)
        exercise125Hessian
        dHat' =
      secondOrderCorrectionObjective
          (gradient exercise125Objective (exercise125Point θ))
          (exercise125SqpStep θ)
          exercise125Hessian
          (exercise125CorrectionStep θ) +
        inner ℝ
          (gradient exercise125Objective (exercise125Point θ) +
              exercise125SqpStep θ + exercise125CorrectionStep θ)
          (dHat' - exercise125CorrectionStep θ) +
        (1 / 2 : ℝ) *
          inner ℝ
            (dHat' - exercise125CorrectionStep θ)
            (dHat' - exercise125CorrectionStep θ) := by
  -- View the correction subproblem as the same identity-Hessian model based at
  -- `exercise125SqpStep θ + exercise125CorrectionStep θ`.
  simpa [secondOrderCorrectionObjective, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using
      exercise125IdentityQuadratic_gap
        (gradient exercise125Objective (exercise125Point θ))
        (exercise125SqpStep θ + exercise125CorrectionStep θ)
        (dHat' - exercise125CorrectionStep θ)

/-- Helper for Chapter12 Exercise 12.5: the trial and corrected exact-penalty gaps have the
closed forms used in the final sign arguments. -/
theorem exercise125PenaltyGapFormulas (σ θ : ℝ) :
    exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ (exercise125TrialPoint θ) -
        exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ (exercise125Point θ) =
      (9 + σ) * Real.sin θ ^ (2 : ℕ) ∧
    exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ (exercise125CorrectedPoint θ) -
        exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ (exercise125Point θ) =
      (((σ + 10) * Real.sin θ ^ (2 : ℕ) + 2 * Real.cos θ - 4) / 4) *
        Real.sin θ ^ (2 : ℕ) := by
  have hcircle : Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hSinSqNonneg : 0 ≤ Real.sin θ ^ (2 : ℕ) := by
    simpa [pow_two] using sq_nonneg (Real.sin θ)
  have hSinQuarticNonneg : 0 ≤ (1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ) := by
    have hSinQuartic : 0 ≤ Real.sin θ ^ (4 : ℕ) := by
      have hsq : 0 ≤ (Real.sin θ ^ (2 : ℕ)) ^ (2 : ℕ) := by
        positivity
      have hpow : (Real.sin θ ^ (2 : ℕ)) ^ (2 : ℕ) = Real.sin θ ^ (4 : ℕ) := by
        ring_nf
      nlinarith [hsq, hpow]
    nlinarith
  have hTrialObjectiveGap :
      exercise125Objective (exercise125TrialPoint θ) -
          exercise125Objective (exercise125Point θ) =
        9 * Real.sin θ ^ (2 : ℕ) := by
    -- Normalize the trial-point objective difference directly from the explicit coordinates.
    simp [exercise125Objective, exercise125TrialPoint, exercise125Point, exercise125SqpStep,
      pow_two]
    ring_nf
    nlinarith [hcircle]
  have hCorrectedObjectiveGap :
      exercise125Objective (exercise125CorrectedPoint θ) -
          exercise125Objective (exercise125Point θ) =
        ((10 * Real.sin θ ^ (2 : ℕ) + 2 * Real.cos θ - 4) / 4) *
          Real.sin θ ^ (2 : ℕ) := by
    -- Normalize the corrected-point objective difference directly from the explicit coordinates.
    simp [exercise125Objective, exercise125CorrectedPoint, exercise125Point, exercise125SqpStep,
      exercise125CorrectionStep, pow_two]
    ring_nf
    nlinarith [hcircle]
  constructor
  · -- Rewrite the trial penalty by the scalar objective gap and the positive constraint
    -- violation.
    rw [exercise125L1ExactPenalty_eq, exercise125L1ExactPenalty_eq, exercise125Point_constraint_eq_zero,
      exercise125TrialPoint_constraint_eq, abs_of_nonneg hSinSqNonneg, sub_eq_add_neg]
    calc
      exercise125Objective (exercise125TrialPoint θ) + σ * Real.sin θ ^ (2 : ℕ) -
          (exercise125Objective (exercise125Point θ) + σ * |0|) =
        (exercise125Objective (exercise125TrialPoint θ) -
            exercise125Objective (exercise125Point θ)) +
          σ * Real.sin θ ^ (2 : ℕ) := by
          ring
      _ = 9 * Real.sin θ ^ (2 : ℕ) + σ * Real.sin θ ^ (2 : ℕ) := by
        rw [hTrialObjectiveGap]
      _ = (9 + σ) * Real.sin θ ^ (2 : ℕ) := by
        ring
  · -- Rewrite the corrected penalty by the scalar objective gap and the positive quartic
    -- constraint violation.
    rw [exercise125L1ExactPenalty_eq, exercise125L1ExactPenalty_eq,
      exercise125CorrectedPoint_constraint_eq, exercise125Point_constraint_eq_zero,
      abs_of_nonneg hSinQuarticNonneg, sub_eq_add_neg]
    calc
      exercise125Objective (exercise125CorrectedPoint θ) +
            σ * ((1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ)) -
          (exercise125Objective (exercise125Point θ) + σ * |0|) =
        (exercise125Objective (exercise125CorrectedPoint θ) -
            exercise125Objective (exercise125Point θ)) +
          σ * ((1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ)) := by
          ring
      _ = ((10 * Real.sin θ ^ (2 : ℕ) + 2 * Real.cos θ - 4) / 4) *
            Real.sin θ ^ (2 : ℕ) +
          σ * ((1 / 4 : ℝ) * Real.sin θ ^ (4 : ℕ)) := by
        rw [hCorrectedObjectiveGap]
      _ = (((σ + 10) * Real.sin θ ^ (2 : ℕ) + 2 * Real.cos θ - 4) / 4) *
            Real.sin θ ^ (2 : ℕ) := by
        ring

#print axioms exercise125Point
#print axioms exercise125Objective
#print axioms exercise125Constraint
#print axioms exercise125Problem
#print axioms exercise125Hessian
#print axioms exercise125ConstraintJacobian
#print axioms exercise125SqpStep
#print axioms exercise125TrialPoint
#print axioms exercise125CorrectionStep
#print axioms exercise125CorrectedPoint

/-- Chapter12 Exercise 12.5 (1): the explicit step `exercise125SqpStep θ` solves the SQP
quadratic subproblem at `x̄ = (cos θ, sin θ)` with `B = I`, expressed through the chapter's
source-facing SQP solution owner. -/
theorem exercise125SqpStep_isSolution (θ : ℝ) :
    isSqpSubproblemSolution
      (gradient exercise125Objective (exercise125Point θ))
      exercise125Hessian
      (exercise125ConstraintJacobian θ)
      (exercise125Problem.constraintVector (exercise125Point θ))
      (exercise125SqpStep θ) := by
  rw [isSqpSubproblemSolution_iff]
  constructor
  · -- The explicit step satisfies the single scalar linearized-constraint equation.
    refine (exercise125SubproblemFeasible_iff θ (exercise125SqpStep θ)).2 ?_
    rw [exercise125Point_constraint_eq_zero]
    simp [exercise125Constraint_gradient_eq, exercise125Point, exercise125SqpStep,
      inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, pow_two]
    ring_nf
  · intro d' hd'
    have hStepFeasible :
        satisfiesSqpLinearizedConstraints
          (exercise125ConstraintJacobian θ)
          (exercise125Problem.constraintVector (exercise125Point θ))
          (exercise125SqpStep θ) := by
      -- Reuse the scalar feasibility bridge for the distinguished SQP step itself.
      refine (exercise125SubproblemFeasible_iff θ (exercise125SqpStep θ)).2 ?_
      rw [exercise125Point_constraint_eq_zero]
      simp [exercise125Constraint_gradient_eq, exercise125Point, exercise125SqpStep,
        inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, pow_two]
      ring_nf
    have hd'Scalar := (exercise125SubproblemFeasible_iff θ d').1 hd'
    have hStepScalar := (exercise125SubproblemFeasible_iff θ (exercise125SqpStep θ)).1 hStepFeasible
    have hConstraintDiff :
        inner ℝ
            (gradient exercise125Constraint (exercise125Point θ))
            (d' - exercise125SqpStep θ) = 0 := by
      -- Two feasible directions have the same scalar residual, so their difference is
      -- orthogonal to the constraint gradient.
      rw [inner_sub_right]
      nlinarith [hd'Scalar, hStepScalar]
    have hLinearZero :
        inner ℝ
            (gradient exercise125Objective (exercise125Point θ) + exercise125SqpStep θ)
            (d' - exercise125SqpStep θ) = 0 := by
      -- The stationarity identity turns the linear term into the vanishing constraint residual.
      rw [exercise125SqpStationarity θ, exercise125ConstraintJacobian_apply]
      simp [real_inner_smul_left, hConstraintDiff]
    have hQuadraticNonneg :
        0 ≤
          (1 / 2 : ℝ) *
            inner ℝ (d' - exercise125SqpStep θ) (d' - exercise125SqpStep θ) := by
      -- The remaining quadratic term is a squared norm written as an inner product.
      have hInnerNonneg :
          0 ≤ inner ℝ (d' - exercise125SqpStep θ) (d' - exercise125SqpStep θ) := by
        simpa using real_inner_self_nonneg (d' - exercise125SqpStep θ)
      nlinarith
    calc
      sqpSubproblemObjective
          (gradient exercise125Objective (exercise125Point θ))
          exercise125Hessian
          (exercise125SqpStep θ) ≤
        sqpSubproblemObjective
            (gradient exercise125Objective (exercise125Point θ))
            exercise125Hessian
            (exercise125SqpStep θ) +
          inner ℝ
            (gradient exercise125Objective (exercise125Point θ) + exercise125SqpStep θ)
            (d' - exercise125SqpStep θ) +
          (1 / 2 : ℝ) * inner ℝ (d' - exercise125SqpStep θ) (d' - exercise125SqpStep θ) := by
        nlinarith [hLinearZero, hQuadraticNonneg]
      _ =
        sqpSubproblemObjective
          (gradient exercise125Objective (exercise125Point θ))
          exercise125Hessian
          d' := by
        symm
        exact exercise125SqpObjective_gap θ d'

/-- Chapter12 Exercise 12.5 (2): for every penalty parameter `σ ≥ 0`, the `L₁` exact penalty
function increases from `x̄` to the trial point `x̄ + d` whenever `sin θ ≠ 0`, expressed
through the chapter's canonical exact-penalty owner. -/
theorem exercise125_penalty_lt_atTrialPoint
    {σ θ : ℝ} (hσ : 0 ≤ σ) (hθ : Real.sin θ ≠ 0) :
    exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ (exercise125Point θ) <
      exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ
        (exercise125TrialPoint θ) := by
  rcases exercise125PenaltyGapFormulas σ θ with ⟨hTrialGap, _⟩
  have hCoeff : 0 < 9 + σ := by
    linarith
  have hSinSq : 0 < Real.sin θ ^ (2 : ℕ) := by
    simpa [pow_two] using sq_pos_of_ne_zero hθ
  have hGapPos : 0 < (9 + σ) * Real.sin θ ^ (2 : ℕ) := by
    exact mul_pos hCoeff hSinSq
  -- The explicit penalty gap is strictly positive because both factors are positive.
  linarith [hTrialGap, hGapPos]

/-- Chapter12 Exercise 12.5 (3): the explicit vector `exercise125CorrectionStep θ` solves the
second-order correction subproblem associated to the base SQP step, expressed through the
chapter's canonical second-order correction owner. -/
theorem exercise125CorrectionStep_isSolution (θ : ℝ) :
    IsSecondOrderCorrectionSubproblemSolution
      (gradient exercise125Objective (exercise125Point θ))
      (exercise125SqpStep θ)
      exercise125Hessian
      (exercise125ConstraintJacobian θ)
      (exercise125Problem.constraintVector (exercise125TrialPoint θ))
      (exercise125CorrectionStep θ) := by
  rw [isSecondOrderCorrectionSubproblemSolution_iff]
  constructor
  · -- The explicit correction step satisfies the scalar correction-feasibility equation.
    have hCorrectionResidual :
        inner ℝ
            (gradient exercise125Constraint (exercise125Point θ))
            (exercise125CorrectionStep θ) =
          -exercise125Constraint (exercise125TrialPoint θ) := by
      -- Normalize the scalar correction residual by the explicit coordinates of the step.
      have hcircle : Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [exercise125TrialPoint_constraint_eq]
      simp [exercise125Constraint_gradient_eq, exercise125Point, exercise125CorrectionStep,
        inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right, pow_two]
      ring_nf
      have hfactor :
          -(Real.cos θ ^ (2 : ℕ)) * Real.sin θ ^ (2 : ℕ) - Real.sin θ ^ (4 : ℕ) =
            -(Real.sin θ ^ (2 : ℕ)) := by
        calc
          -(Real.cos θ ^ (2 : ℕ)) * Real.sin θ ^ (2 : ℕ) - Real.sin θ ^ (4 : ℕ) =
            -((Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ)) * Real.sin θ ^ (2 : ℕ)) := by
              ring
          _ = -(Real.sin θ ^ (2 : ℕ)) := by
            rw [hcircle]
            ring
      simpa [pow_two] using hfactor
    refine (exercise125LinearizedConstraint_iff θ
      (exercise125Problem.constraintVector (exercise125TrialPoint θ))
      (exercise125CorrectionStep θ)).2 ?_
    simpa using hCorrectionResidual
  · intro dHat' hdHat'
    have hCorrectionFeasible :
        satisfiesSqpLinearizedConstraints
          (exercise125ConstraintJacobian θ)
          (exercise125Problem.constraintVector (exercise125TrialPoint θ))
          (exercise125CorrectionStep θ) := by
      -- Reuse the scalar feasibility bridge for the distinguished correction step itself.
      have hCorrectionResidual :
          inner ℝ
              (gradient exercise125Constraint (exercise125Point θ))
              (exercise125CorrectionStep θ) =
            -exercise125Constraint (exercise125TrialPoint θ) := by
        have hcircle : Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ) = 1 := by
          nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [exercise125TrialPoint_constraint_eq]
        simp [exercise125Constraint_gradient_eq, exercise125Point, exercise125CorrectionStep,
          inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
          EuclideanSpace.inner_single_right, pow_two]
        ring_nf
        have hfactor :
            -(Real.cos θ ^ (2 : ℕ)) * Real.sin θ ^ (2 : ℕ) - Real.sin θ ^ (4 : ℕ) =
              -(Real.sin θ ^ (2 : ℕ)) := by
          calc
            -(Real.cos θ ^ (2 : ℕ)) * Real.sin θ ^ (2 : ℕ) - Real.sin θ ^ (4 : ℕ) =
              -((Real.cos θ ^ (2 : ℕ) + Real.sin θ ^ (2 : ℕ)) * Real.sin θ ^ (2 : ℕ)) := by
                ring
            _ = -(Real.sin θ ^ (2 : ℕ)) := by
              rw [hcircle]
              ring
        simpa [pow_two] using hfactor
      refine (exercise125LinearizedConstraint_iff θ
        (exercise125Problem.constraintVector (exercise125TrialPoint θ))
        (exercise125CorrectionStep θ)).2 ?_
      simpa using hCorrectionResidual
    have hdHatScalar := (exercise125LinearizedConstraint_iff θ
      (exercise125Problem.constraintVector (exercise125TrialPoint θ))
      dHat').1 hdHat'
    have hCorrectionScalar := (exercise125LinearizedConstraint_iff θ
      (exercise125Problem.constraintVector (exercise125TrialPoint θ))
      (exercise125CorrectionStep θ)).1 hCorrectionFeasible
    have hConstraintDiff :
        inner ℝ
            (gradient exercise125Constraint (exercise125Point θ))
            (dHat' - exercise125CorrectionStep θ) = 0 := by
      -- Two correction-feasible directions have the same scalar residual, so their difference is
      -- orthogonal to the same constraint gradient.
      rw [inner_sub_right]
      nlinarith [hdHatScalar, hCorrectionScalar]
    have hLinearZero :
        inner ℝ
            (gradient exercise125Objective (exercise125Point θ) +
              exercise125SqpStep θ + exercise125CorrectionStep θ)
            (dHat' - exercise125CorrectionStep θ) = 0 := by
      -- The shifted stationarity identity again turns the linear term into the vanishing
      -- constraint residual.
      rw [exercise125CorrectionStationarity θ, exercise125ConstraintJacobian_apply]
      simp [real_inner_smul_left, hConstraintDiff]
    have hQuadraticNonneg :
        0 ≤
          (1 / 2 : ℝ) *
            inner ℝ
              (dHat' - exercise125CorrectionStep θ)
              (dHat' - exercise125CorrectionStep θ) := by
      -- The remaining quadratic term is a squared norm written as an inner product.
      have hInnerNonneg :
          0 ≤
            inner ℝ
              (dHat' - exercise125CorrectionStep θ)
              (dHat' - exercise125CorrectionStep θ) := by
        simpa using real_inner_self_nonneg (dHat' - exercise125CorrectionStep θ)
      nlinarith
    calc
      secondOrderCorrectionObjective
          (gradient exercise125Objective (exercise125Point θ))
          (exercise125SqpStep θ)
          exercise125Hessian
          (exercise125CorrectionStep θ) ≤
        secondOrderCorrectionObjective
            (gradient exercise125Objective (exercise125Point θ))
            (exercise125SqpStep θ)
            exercise125Hessian
            (exercise125CorrectionStep θ) +
          inner ℝ
            (gradient exercise125Objective (exercise125Point θ) +
              exercise125SqpStep θ + exercise125CorrectionStep θ)
            (dHat' - exercise125CorrectionStep θ) +
          (1 / 2 : ℝ) *
            inner ℝ
              (dHat' - exercise125CorrectionStep θ)
              (dHat' - exercise125CorrectionStep θ) := by
        nlinarith [hLinearZero, hQuadraticNonneg]
      _ =
        secondOrderCorrectionObjective
          (gradient exercise125Objective (exercise125Point θ))
          (exercise125SqpStep θ)
          exercise125Hessian
          dHat' := by
        symm
        exact exercise125CorrectionObjective_gap θ dHat'

/-- Chapter12 Exercise 12.5 (4): for every `σ ≥ 0`, the corrected point `x̄ + d + d̂` has
smaller `L₁` exact penalty value than `x̄` once `|θ|` is sufficiently small and nonzero. -/
theorem exercise125_penalty_atCorrectedPoint_lt
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ δ > 0, ∀ {θ : ℝ}, 0 < |θ| → |θ| < δ →
      exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ
          (exercise125CorrectedPoint θ) <
        exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ
          (exercise125Point θ) := by
  let bracket : ℝ → ℝ := fun t ↦
    (σ + 10) * Real.sin t ^ (2 : ℕ) + 2 * Real.cos t - 4
  have hBracketCont : Continuous bracket := by
    -- The bracket is a continuous scalar combination of `sin` and `cos`.
    continuity
  have hBracketZero : bracket 0 = -2 := by
    norm_num [bracket]
  rcases (Metric.continuousAt_iff.1 hBracketCont.continuousAt) 1 zero_lt_one with
    ⟨δ0, hδ0_pos, hδ0⟩
  refine ⟨min δ0 Real.pi, lt_min hδ0_pos Real.pi_pos, ?_⟩
  intro θ hθabs_pos hθabs_lt
  rcases exercise125PenaltyGapFormulas σ θ with ⟨_, hCorrectedGap⟩
  have hθDist : dist θ 0 < δ0 := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hθabs_lt (min_le_left δ0 Real.pi)
  have hBracketNear : dist (bracket θ) (bracket 0) < 1 := hδ0 hθDist
  have hBracketNeg : bracket θ < -1 := by
    -- The bracket stays negative near `0` because its value there is `-2`.
    have hAbs : |bracket θ - bracket 0| < 1 := by
      simpa [Real.dist_eq] using hBracketNear
    have hWindow := abs_lt.mp hAbs
    nlinarith [hBracketZero, hWindow.2]
  have hθInterval : -Real.pi < θ ∧ θ < Real.pi := by
    exact abs_lt.mp (lt_of_lt_of_le hθabs_lt (min_le_right δ0 Real.pi))
  have hθne : θ ≠ 0 := by
    intro hθzero
    simp [hθzero] at hθabs_pos
  have hSinNe : Real.sin θ ≠ 0 := by
    intro hSinZero
    exact hθne ((Real.sin_eq_zero_iff_of_lt_of_lt hθInterval.1 hθInterval.2).1 hSinZero)
  have hSinSqPos : 0 < Real.sin θ ^ (2 : ℕ) := by
    simpa [pow_two] using sq_pos_of_ne_zero hSinNe
  have hFactorNeg : bracket θ / 4 < 0 := by
    nlinarith [hBracketNeg]
  have hGapNeg : (bracket θ / 4) * Real.sin θ ^ (2 : ℕ) < 0 := by
    exact mul_neg_of_neg_of_pos hFactorNeg hSinSqPos
  -- The exact corrected-point penalty gap is negative on this punctured neighborhood.
  have hGapNeg' :
      (((σ + 10) * Real.sin θ ^ (2 : ℕ) + 2 * Real.cos θ - 4) / 4) *
          Real.sin θ ^ (2 : ℕ) < 0 := by
    simpa [bracket] using hGapNeg
  linarith [hCorrectedGap, hGapNeg']

end
