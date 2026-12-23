/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Defs
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_3

noncomputable section

open Filter

section

local notation "Point" => LagrangeNewtonPoint
local notation "Multiplier" => LagrangeNewtonMultiplier

-- Domain sampling for this file:
-- * source-facing layer: the concrete Maratos data `f`, `c`, `x̄(ε)`, `d̄(ε)`;
-- * core/canonical layer: `EqualityConstrainedProblem`,
--   `IsMinOn`, `sqpSubproblemObjective`, `satisfiesSqpLinearizedConstraints`, and
--   `maratosProblem.toStandardPenaltyProblem.l1ExactPenalty` through
--   `Chapter12/Theorem_12_7_3`;
-- * bridge/view layer here: the Maratos example as a concrete equality-constrained problem plus
--   its single-column linearized constraint Jacobian and Hessian model.
--
-- The file therefore keeps only the concrete Maratos data locally and reuses the chapter owner
-- declarations for the SQP subproblem and `L₁` exact penalty surfaces.

/-- The Maratos-effect objective is `f(u, v) = 3 * v^2 - 2 * u`. -/
def maratosObjective (x : Point 2) : ℝ :=
  3 * (x 1) ^ (2 : ℕ) - 2 * x 0

/-- The Maratos-effect equality constraint is `c(u, v) = u - v^2`. -/
def maratosConstraint (x : Point 2) : ℝ :=
  x 0 - (x 1) ^ (2 : ℕ)

/-- The reference solution `x* = (0, 0)` in the Maratos example. -/
def maratosSolution : Point 2 :=
  0

/-- The Maratos example as the equality-constrained problem with objective `maratosObjective`
and the single equality constraint `maratosConstraint`. -/
def maratosProblem : EqualityConstrainedProblem 2 1 where
  objective := maratosObjective
  constraint := fun _ ↦ maratosConstraint

/-- The source path `x̄(ε) = (ε^2, ε)` used to exhibit the Maratos effect. -/
def maratosPath (ε : ℝ) : Point 2 :=
  EuclideanSpace.single 0 (ε ^ (2 : ℕ)) + EuclideanSpace.single 1 ε

/-- The QP step `d̄(ε) = (-2 * ε^2, -ε)` attached to `maratosPath ε`. -/
def maratosStep (ε : ℝ) : Point 2 :=
  EuclideanSpace.single 0 (-2 * ε ^ (2 : ℕ)) + EuclideanSpace.single 1 (-ε)

/-- The trial point `x̄(ε) + d̄(ε)` produced by the Maratos example. -/
def maratosTrialPoint (ε : ℝ) : Point 2 :=
  maratosPath ε + maratosStep ε

/-- The Hessian model `B = diag(0, 2)` used in the Maratos SQP subproblem, so that
`(1 / 2) * ⟪d, B d⟫ = d₂^2`. -/
def maratosHessian : Point 2 →L[ℝ] Point 2 :=
  ((EuclideanSpace.proj 1 : Point 2 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 1 (2 : ℝ)))

/-- The single-column linearized constraint Jacobian `A(x̄(ε))` for the Maratos example,
viewed as a continuous linear map `ℝ → ℝ²`. -/
def maratosConstraintJacobian (ε : ℝ) : Multiplier 1 →L[ℝ] Point 2 :=
  ((EuclideanSpace.proj 0 : Multiplier 1 →L[ℝ] ℝ).smulRight
    (gradient maratosConstraint (maratosPath ε)))

/-- The unique constraint component of `maratosProblem` is `maratosConstraint`. -/
@[simp] theorem maratosProblem_constraint_apply (x : Point 2) :
    maratosProblem.constraint 0 x = maratosConstraint x :=
  rfl

/-- The unique coordinate of `maratosProblem.constraintVector x` is `maratosConstraint x`. -/
@[simp] theorem maratosProblem_constraintVector_apply (x : Point 2) :
    maratosProblem.constraintVector x 0 = maratosConstraint x := by
  exact EqualityConstrainedProblem.constraintVector_apply maratosProblem x 0

/-- For the single Maratos equality constraint, the canonical linearized feasibility predicate
reduces to the scalar source equation
`⟪∇ c(x̄(ε)), d⟫ = -c(x̄(ε))`. -/
theorem maratosSubproblemFeasible_iff (ε : ℝ) (d : Point 2) :
    satisfiesSqpLinearizedConstraints
      (maratosConstraintJacobian ε)
      (maratosProblem.constraintVector (maratosPath ε))
      d ↔
      inner ℝ (gradient maratosConstraint (maratosPath ε)) d =
        -maratosConstraint (maratosPath ε) := by
  have hAdjoint :
      (maratosConstraintJacobian ε).adjoint d =
        EuclideanSpace.single 0 (inner ℝ (gradient maratosConstraint (maratosPath ε)) d) := by
    -- Evaluate the only multiplier coordinate through the adjoint identity.
    ext i
    fin_cases i
    simpa [maratosConstraintJacobian, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_right, one_smul] using
      ((maratosConstraintJacobian ε).adjoint_inner_left
        (EuclideanSpace.single 0 (1 : ℝ)) d)
  -- Read the unique multiplier coordinate of the adjoint equation.
  rw [satisfiesSqpLinearizedConstraints_iff, hAdjoint]
  constructor
  · intro h
    have h0 := congrArg (fun v : Multiplier 1 ↦ v 0) h
    simpa [maratosProblem_constraintVector_apply] using h0
  · intro h
    ext i
    fin_cases i
    simpa [maratosProblem_constraintVector_apply] using h

/-- For the single Maratos equality constraint, the chapter exact-penalty owner reduces to the
source scalar formula `f(x) + σ * |c(x)|`. -/
theorem maratosL1ExactPenalty_eq (σ : ℝ) (x : Point 2) :
    maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ x =
      maratosObjective x + σ * |maratosConstraint x| := by
  -- Collapse the one-coordinate violation vector to the scalar constraint value.
  rw [StandardPenaltyProblem.l1ExactPenalty_apply]
  have hViolation :
      c⁽-⁾[maratosProblem.toStandardPenaltyProblem] x =
        EuclideanSpace.single 0 (maratosConstraint x) := by
    ext i
    fin_cases i
    simp [StandardPenaltyProblem.constraintViolation,
      EqualityConstrainedProblem.toStandardPenaltyProblem, StandardPenaltyProblem.constraint, maratosProblem]
  have hSingleNorm :
      ‖((EuclideanSpace.single 0 (maratosConstraint x)).ofLp : Fin 1 → ℝ)‖₁ =
        |maratosConstraint x| := by
    simp [_root_.l1Norm_eq_sum_abs]
  rw [hViolation, hSingleNorm]
  simpa [maratosProblem, EqualityConstrainedProblem.toStandardPenaltyProblem]

/-- Helper for Chapter12 Remark 12.4-extra-1: the Maratos one-column Jacobian adjoint returns
the unique multiplier coordinate `⟪d, ∇ c(x̄(ε))⟫`. -/
theorem maratosConstraintJacobian_adjoint_apply (ε : ℝ) (d : Point 2) :
    (maratosConstraintJacobian ε).adjoint d =
      EuclideanSpace.single 0 (inner ℝ (gradient maratosConstraint (maratosPath ε)) d) := by
  -- Evaluate the only multiplier coordinate through the adjoint identity.
  ext i
  fin_cases i
  simpa [maratosConstraintJacobian, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.inner_single_right, one_smul] using
    ((maratosConstraintJacobian ε).adjoint_inner_left
      (EuclideanSpace.single 0 (1 : ℝ)) d)

/-- Helper for Chapter12 Remark 12.4-extra-1: the source path `x̄(ε)` satisfies the equality
constraint vector exactly. -/
theorem maratosPath_constraintVector_eq_zero (ε : ℝ) :
    maratosProblem.constraintVector (maratosPath ε) = 0 := by
  -- Expand the single constraint coordinate at the explicit path.
  ext i
  fin_cases i
  simp [maratosProblem, maratosPath, maratosConstraint]

/-- Helper for Chapter12 Remark 12.4-extra-1: the `i`-th coordinate projection on `ℝ²` has the
expected Fréchet derivative. -/
theorem maratosCoord_hasFDerivAt (x : Point 2) (i : Fin 2) :
    HasFDerivAt
      (fun y : Point 2 ↦ y i)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Point 2 →L[ℝ] ℝ)
      x := by
  -- Reuse the standard `WithLp` coordinate derivative API directly.
  simpa using
    (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) x i)

/-- Helper for Chapter12 Remark 12.4-extra-1: the Riesz dual of the scaled basis vector
`a • eᵢ` is the scaled coordinate projection. -/
theorem maratosToDualSingleEqSmulProj (i : Fin 2) (a : ℝ) :
    InnerProductSpace.toDual ℝ (Point 2) (EuclideanSpace.single i a) =
      a • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : Point 2 →L[ℝ] ℝ) := by
  -- Evaluate both continuous linear maps on an arbitrary vector and compare coordinates.
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

/-- Helper for Chapter12 Remark 12.4-extra-1: the Maratos constraint has pointwise gradient
`(1, -2 x₁)` at `x`. -/
theorem maratosConstraint_hasGradientAt (x : Point 2) :
    HasGradientAt
      maratosConstraint
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (-2 * x 1))
      x := by
  -- Route correction: prove a pointwise `HasGradientAt` witness and only then read off the
  -- canonical gradient, instead of forcing a brittle global `gradient = fun _ ↦ ...` transport.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord0 := maratosCoord_hasFDerivAt x 0
  have hcoord1 := maratosCoord_hasFDerivAt x 1
  let hRaw := hcoord0.sub (hcoord1.pow 2)
  -- Normalize the raw coordinate derivative to the Riesz-dual form of the announced gradient.
  refine (hRaw.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [maratosToDualSingleEqSmulProj, sub_eq_add_neg, nsmul_eq_mul]
  · filter_upwards with y
    simp [maratosConstraint, sub_eq_add_neg]

/-- Helper for Chapter12 Remark 12.4-extra-1: the Maratos objective has pointwise gradient
`(-2, 6 x₁)` at `x`. -/
theorem maratosObjective_hasGradientAt (x : Point 2) :
    HasGradientAt
      maratosObjective
      (EuclideanSpace.single 0 (-2 : ℝ) + EuclideanSpace.single 1 (6 * x 1))
      x := by
  -- Use the same pointwise derivative interface as for the constraint polynomial.
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcoord0 := maratosCoord_hasFDerivAt x 0
  have hcoord1 := maratosCoord_hasFDerivAt x 1
  let hRaw := ((hcoord1.pow 2).const_mul (3 : ℝ)).sub (hcoord0.const_mul (2 : ℝ))
  -- Normalize the polynomial derivative map into the Riesz dual of the explicit gradient vector.
  refine (hRaw.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext v
    simp [maratosToDualSingleEqSmulProj, sub_eq_add_neg, smul_smul, nsmul_eq_mul]
    ring_nf
  · filter_upwards with y
    simp [maratosObjective, sub_eq_add_neg]

/-- Helper for Chapter12 Remark 12.4-extra-1: the gradient of
`maratosConstraint x = x₀ - x₁²` is `(1, -2 x₁)` at `x`. -/
theorem maratosConstraint_gradient_eq (x : Point 2) :
    gradient maratosConstraint x =
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (-2 * x 1) := by
  -- Read the canonical gradient from the pointwise `HasGradientAt` witness.
  exact (maratosConstraint_hasGradientAt x).gradient

/-- Helper for Chapter12 Remark 12.4-extra-1: the gradient of
`maratosObjective x = 3 x₁² - 2 x₀` is `(-2, 6 x₁)` at `x`. -/
theorem maratosObjective_gradient_eq (x : Point 2) :
    gradient maratosObjective x =
      EuclideanSpace.single 0 (-2 : ℝ) + EuclideanSpace.single 1 (6 * x 1) := by
  -- Read the canonical gradient from the pointwise `HasGradientAt` witness.
  exact (maratosObjective_hasGradientAt x).gradient

/-- Helper for Chapter12 Remark 12.4-extra-1: at the source path `x̄(ε)`, the constraint
gradient is `(1, -2 ε)`. -/
theorem maratosConstraintGradient_atPath (ε : ℝ) :
    gradient maratosConstraint (maratosPath ε) =
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (-2 * ε) := by
  -- Specialize the pointwise gradient formula at the source path `x̄(ε)`.
  simpa [maratosConstraint_gradient_eq, maratosPath]

/-- Helper for Chapter12 Remark 12.4-extra-1: at the source path `x̄(ε)`, the objective
gradient is `(-2, 6 ε)`. -/
theorem maratosObjectiveGradient_atPath (ε : ℝ) :
    gradient maratosObjective (maratosPath ε) =
      EuclideanSpace.single 0 (-2 : ℝ) + EuclideanSpace.single 1 (6 * ε) := by
  -- Specialize the pointwise gradient formula at the source path `x̄(ε)`.
  simpa [maratosObjective_gradient_eq, maratosPath]

/-- Helper for Chapter12 Remark 12.4-extra-1: among linearly feasible directions, the Maratos
SQP model gap from `d̄(ε)` is the perfect square `(d₂ + ε)^2`. -/
theorem maratosSubproblemObjective_sub_step_eq_sq
    {ε : ℝ} {d : Point 2}
    (hd :
      satisfiesSqpLinearizedConstraints
        (maratosConstraintJacobian ε)
        (maratosProblem.constraintVector (maratosPath ε))
        d) :
    sqpSubproblemObjective
        (gradient maratosObjective (maratosPath ε))
        maratosHessian
        d -
      sqpSubproblemObjective
        (gradient maratosObjective (maratosPath ε))
        maratosHessian
        (maratosStep ε) =
      (d 1 + ε) ^ (2 : ℕ) := by
  have hPathConstraint : maratosConstraint (maratosPath ε) = 0 := by
    have h0 :=
      congrArg (fun v : Multiplier 1 ↦ v 0) (maratosPath_constraintVector_eq_zero ε)
    simpa using h0
  have hLinear : d 0 = 2 * ε * d 1 := by
    rw [maratosSubproblemFeasible_iff ε d, hPathConstraint,
      maratosConstraintGradient_atPath] at hd
    have hInner : d 0 + (-2 * ε) * d 1 = 0 := by
      simpa [inner_add_left, EuclideanSpace.inner_single_left] using hd
    linarith
  have hObjectiveAtDirection :
      sqpSubproblemObjective
          (gradient maratosObjective (maratosPath ε))
          maratosHessian
          d =
        d 1 ^ (2 : ℕ) + 2 * ε * d 1 := by
    have hHessianD : maratosHessian d = EuclideanSpace.single 1 (2 * d 1) := by
      ext i <;> fin_cases i
      · simp [maratosHessian, ContinuousLinearMap.smulRight_apply]
      · simp [maratosHessian, ContinuousLinearMap.smulRight_apply]
        ring
    -- Rewrite the feasible-direction objective to a one-variable quadratic.
    rw [sqpSubproblemObjective_eq, maratosObjectiveGradient_atPath, hHessianD]
    simp [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    rw [hLinear]
    ring
  have hObjectiveAtStep :
      sqpSubproblemObjective
          (gradient maratosObjective (maratosPath ε))
          maratosHessian
          (maratosStep ε) =
        -(ε ^ (2 : ℕ)) := by
    have hHessianStep :
        maratosHessian (maratosStep ε) = EuclideanSpace.single 1 (-2 * ε) := by
      ext i <;> fin_cases i
      · simp [maratosHessian, maratosStep, ContinuousLinearMap.smulRight_apply]
      · simp [maratosHessian, maratosStep, ContinuousLinearMap.smulRight_apply]
        ring
    -- Evaluate the same quadratic model at the explicit SQP step `d̄(ε)`.
    rw [sqpSubproblemObjective_eq, maratosObjectiveGradient_atPath, hHessianStep]
    simp [maratosStep, inner_add_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
    ring
  -- Subtract the step value and complete the square.
  rw [hObjectiveAtDirection, hObjectiveAtStep]
  ring

/-- Helper for Chapter12 Remark 12.4-extra-1: the Maratos trial point is the single-coordinate
vector `(-ε², 0)`. -/
theorem maratosTrialPoint_eq_single (ε : ℝ) :
    maratosTrialPoint ε = EuclideanSpace.single 0 (-(ε ^ (2 : ℕ))) := by
  -- Add the explicit path and step coordinates and cancel the second component.
  ext i <;> fin_cases i
  · simp [maratosTrialPoint, maratosPath, maratosStep]
    ring
  · simp [maratosTrialPoint, maratosPath, maratosStep]

#print axioms maratosObjective
#print axioms maratosConstraint
#print axioms maratosSolution
#print axioms maratosProblem
#print axioms maratosPath
#print axioms maratosStep
#print axioms maratosTrialPoint
#print axioms maratosHessian
#print axioms maratosConstraintJacobian

/-- Chapter12 Remark 12.4-extra-1 (1): `maratosStep ε = d̄(ε)` solves the quadratic programming
subproblem `(12.4.6)`-`(12.4.7)`, expressed through the chapter's canonical SQP subproblem
owner. -/
theorem maratosStep_isMinOn_smoothExactPenaltySubproblem (ε : ℝ) :
    IsMinOn
      (sqpSubproblemObjective
        (gradient maratosObjective (maratosPath ε))
        maratosHessian)
      {d |
        satisfiesSqpLinearizedConstraints
          (maratosConstraintJacobian ε)
          (maratosProblem.constraintVector (maratosPath ε))
          d}
      (maratosStep ε) := by
  refine isMinOn_iff.mpr ?_
  intro d hd
  -- Compare every feasible direction to `d̄(ε)` through the completed-square gap.
  have hGap := maratosSubproblemObjective_sub_step_eq_sq (ε := ε) (d := d) hd
  have hSquareNonneg : 0 ≤ (d 1 + ε) ^ (2 : ℕ) := sq_nonneg (d 1 + ε)
  linarith

/-- Chapter12 Remark 12.4-extra-1 (2): the trial-point error satisfies the quadratic-order
estimate `(12.4.9)`,
`‖maratosTrialPoint ε - maratosSolution‖ = O(‖maratosPath ε - maratosSolution‖^2)` at `ε = 0`. -/
theorem maratosExample_trialPointError_isBigO_sqPathError :
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun ε : ℝ ↦ ‖maratosTrialPoint ε - maratosSolution‖)
      (fun ε : ℝ ↦ ‖maratosPath ε - maratosSolution‖ ^ (2 : ℕ)) := by
  refine Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall ?_
  intro ε
  have hTrialNorm :
      ‖maratosTrialPoint ε - maratosSolution‖ = ε ^ (2 : ℕ) := by
    -- Normalize the trial point to a single coordinate and collapse its norm.
    rw [maratosSolution, sub_zero, maratosTrialPoint_eq_single, PiLp.norm_single]
    simp [Real.norm_eq_abs, abs_of_nonneg (pow_two_nonneg ε)]
  have hPathNormSq :
      ‖maratosPath ε - maratosSolution‖ ^ (2 : ℕ) =
        ε ^ (2 : ℕ) + ε ^ (4 : ℕ) := by
    -- Expand the squared Euclidean norm of `x̄(ε) = (ε², ε)`.
    rw [maratosSolution, sub_zero, pow_two]
    calc
      ‖maratosPath ε‖ * ‖maratosPath ε‖ = ε * ε * (ε * ε) + ε * ε := by
        simpa [maratosPath, dotProduct, Fin.sum_univ_two, pow_two] using
          (EuclideanSpace.real_norm_sq_eq (maratosPath ε))
      _ = ε ^ (2 : ℕ) + ε ^ (4 : ℕ) := by
        ring
  have hle :
      ‖maratosTrialPoint ε - maratosSolution‖ ≤
        ‖maratosPath ε - maratosSolution‖ ^ (2 : ℕ) := by
    rw [hTrialNorm, hPathNormSq]
    have hε4 : 0 ≤ ε ^ (4 : ℕ) := by positivity
    nlinarith
  simpa [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hle

/-- Chapter12 Remark 12.4-extra-1 (3): the objective value at `x̄(ε)` is
`f(x̄(ε)) = ε^2`. -/
theorem maratosExample_objective_atPath (ε : ℝ) :
    maratosObjective (maratosPath ε) = ε ^ (2 : ℕ) := by
  -- Expand `f(u, v) = 3 v² - 2 u` at `u = ε²`, `v = ε`.
  simp [maratosObjective, maratosPath]
  ring

/-- Chapter12 Remark 12.4-extra-1 (4): the equality constraint is satisfied at `x̄(ε)`,
so `c(x̄(ε)) = 0`. -/
theorem maratosExample_constraint_atPath (ε : ℝ) :
    maratosConstraint (maratosPath ε) = 0 := by
  -- Read the unique coordinate of the already-normalized constraint vector.
  have h0 :=
    congrArg (fun v : Multiplier 1 ↦ v 0) (maratosPath_constraintVector_eq_zero ε)
  simpa using h0

/-- Chapter12 Remark 12.4-extra-1 (5): the objective value at the trial point is
`f(x̄(ε) + d̄(ε)) = 2 * ε^2`. -/
theorem maratosExample_objective_atTrialPoint (ε : ℝ) :
    maratosObjective (maratosTrialPoint ε) = 2 * ε ^ (2 : ℕ) := by
  -- Replace the trial point by its single-coordinate normal form.
  rw [maratosTrialPoint_eq_single]
  simp [maratosObjective]

/-- Chapter12 Remark 12.4-extra-1 (6): the trial point violates the equality constraint by
`c(x̄(ε) + d̄(ε)) = -ε^2`. -/
theorem maratosExample_constraint_atTrialPoint (ε : ℝ) :
    maratosConstraint (maratosTrialPoint ε) = -(ε ^ (2 : ℕ)) := by
  -- Replace the trial point by its single-coordinate normal form.
  rw [maratosTrialPoint_eq_single]
  simp [maratosConstraint]

/-- Chapter12 Remark 12.4-extra-1 (7): for every nonzero `ε`, the Maratos trial point has a
worse objective value than `x̄(ε)`, i.e.
`maratosObjective (maratosTrialPoint ε) > maratosObjective (maratosPath ε)`. -/
theorem maratosExample_objective_increases
    (ε : ℝ) (hε : ε ≠ 0) :
    maratosObjective (maratosTrialPoint ε) > maratosObjective (maratosPath ε) := by
  -- Compare the two explicit objective formulas by the positive square `ε²`.
  rw [maratosExample_objective_atTrialPoint, maratosExample_objective_atPath]
  have hsq : 0 < ε ^ (2 : ℕ) := sq_pos_of_ne_zero hε
  nlinarith

/-- Chapter12 Remark 12.4-extra-1 (8): for every nonzero `ε`, the trial point has larger
absolute constraint violation than `x̄(ε)`, i.e.
`|maratosConstraint (maratosTrialPoint ε)| > |maratosConstraint (maratosPath ε)|`. -/
theorem maratosExample_constraintViolation_increases
    (ε : ℝ) (hε : ε ≠ 0) :
    |maratosConstraint (maratosTrialPoint ε)| >
      |maratosConstraint (maratosPath ε)| := by
  -- Reduce to the positivity of the nonzero square `ε²`.
  rw [maratosExample_constraint_atTrialPoint, maratosExample_constraint_atPath]
  have hsq : 0 < ε ^ (2 : ℕ) := sq_pos_of_ne_zero hε
  simpa [abs_neg, abs_of_nonneg (pow_two_nonneg ε)] using hsq

/-- Chapter12 Remark 12.4-extra-1 (9): for every positive penalty parameter `σ` and positive
`ε`, the Chapter 12 `L₁` exact penalty function also increases at the Maratos trial point, so
the full step is not acceptable for this merit function. The statement uses the chapter's
canonical exact-penalty owner `maratosProblem.toStandardPenaltyProblem.l1ExactPenalty`. -/
theorem maratosExample_l1Penalty_increases
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosTrialPoint ε) >
      maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosPath ε) := by
  -- Rewrite both penalty values to the scalar source formula and compare the remaining squares.
  rw [maratosL1ExactPenalty_eq, maratosL1ExactPenalty_eq]
  rw [maratosExample_objective_atTrialPoint, maratosExample_objective_atPath,
    maratosExample_constraint_atTrialPoint, maratosExample_constraint_atPath]
  have hsq : 0 < ε ^ (2 : ℕ) := by positivity
  have hfactor : 0 < 1 + σ := by linarith
  have hprod : 0 < (1 + σ) * ε ^ (2 : ℕ) := mul_pos hfactor hsq
  rw [abs_neg, abs_of_nonneg (pow_two_nonneg ε), abs_zero]
  nlinarith [hprod]

end
