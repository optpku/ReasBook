/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Corollary_12_3_4.ForwardBigO
import ReasLib.Analysis.Calculus.StrictIncrement

noncomputable section

open Filter

section Chapter12Corollary1234

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
local notation "∇" => @gradient ℝ Point _ _ _ _

/-- The projected stationarity-residual ratio from `(12.3.27)`,
`‖P_k [∇ f(x_k + d_k) - A(x_k + d_k) λ_k]‖ / ‖d_k‖`,
with `P_k = problem.activeConstraintNullspaceProjection (x k) xStar`. -/
def sqpProjectedStationarityResidualRatio
    (problem : StandardPenaltyProblem n m)
    (xStar : Point)
    (x d : ℕ → Point)
    (lam : ℕ → Multiplier) : ℕ → ℝ :=
  fun k ↦
    ‖problem.activeConstraintNullspaceProjection (x k) xStar
        (∇ problem.objective (x k + d k) -
          problem.activeConstraintJacobian (x k + d k) xStar (lam k))‖ /
      ‖d k‖

/-- Unfolding `sqpProjectedStationarityResidualRatio problem xStar x d lam k` gives the
displayed quotient from `(12.3.27)`. -/
theorem sqpProjectedStationarityResidualRatio_apply
    (problem : StandardPenaltyProblem n m)
    (xStar : Point)
    (x d : ℕ → Point)
    (lam : ℕ → Multiplier) (k : ℕ) :
    sqpProjectedStationarityResidualRatio problem xStar x d lam k =
      ‖problem.activeConstraintNullspaceProjection (x k) xStar
          (∇ problem.objective (x k + d k) -
            problem.activeConstraintJacobian (x k + d k) xStar (lam k))‖ /
        ‖d k‖ :=
  rfl

namespace HasSuperlinearlyConvergentStep

/-- Helper for Chapter12 Corollary 12.3.4: after substituting the SQP stationarity identity
`hLam`, the projected stationarity residual plus the projected Hessian-model error splits into a
fixed-`λ*` Taylor remainder and the projected Jacobian-variation multiplier term. -/
private lemma projectedStationarityResidual_add_projectedHessianError_eq
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    {k : ℕ}
    (hLamk :
      ∇ problem.objective (x k) -
          problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
          B k (d k) =
        problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar)) :
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          (∇ problem.objective (x k + d k) -
            problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
        problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)) =
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          ((∇ problem.objective (x k + d k) -
              problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
            (∇ problem.objective (x k) -
              problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
            problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k)) +
        problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          (((problem.activeConstraintJacobian (x k) h1231.xStar -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar)
              (lam k - h1231.lamStar))) := by
  let Pk : Point →L[ℝ] Point :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
  let Ak : Multiplier →L[ℝ] Point :=
    problem.activeConstraintJacobian (x k) h1231.xStar
  let Atrial : Multiplier →L[ℝ] Point :=
    problem.activeConstraintJacobian (x k + d k) h1231.xStar
  let WStar : Point →L[ℝ] Point :=
    problem.lagrangianHessianAt h1231.xStar h1231.lamStar
  have hLamDecomp : lam k = (lam k - h1231.lamStar) + h1231.lamStar := by
    abel
  have hBdk :
      B k (d k) =
        Ak (lam k - h1231.lamStar) -
          (∇ problem.objective (x k) - Ak h1231.lamStar) := by
    exact (eq_sub_iff_add_eq).2 (by simpa [Ak, add_comm] using hLamk)
  have hInside :
      ∇ problem.objective (x k + d k) - Atrial (lam k) + (B k - WStar) (d k) =
        ((∇ problem.objective (x k + d k) - Atrial h1231.lamStar) -
            (∇ problem.objective (x k) - Ak h1231.lamStar) -
            WStar (d k)) +
          ((Ak - Atrial) (lam k - h1231.lamStar)) := by
    -- Expand the multiplier at `x_k + d_k`, substitute the centered stationarity relation at
    -- `x_k`, and regroup the two resulting pieces.
    rw [hLamDecomp, ContinuousLinearMap.map_add, ContinuousLinearMap.sub_apply, hBdk,
      ContinuousLinearMap.sub_apply]
    abel
  -- Apply the current nullspace projection to the normalized vector identity and distribute
  -- the projection across the sum.
  calc
    Pk
        (∇ problem.objective (x k + d k) -
          problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
      Pk ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)) =
        Pk
          (∇ problem.objective (x k + d k) -
            problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k) +
            (B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)) := by
              simp [Pk]
    _ =
        Pk
          (((∇ problem.objective (x k + d k) -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
              (∇ problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
              problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k)) +
            ((problem.activeConstraintJacobian (x k) h1231.xStar -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar)
              (lam k - h1231.lamStar))) := by
                simpa [Pk, Ak, Atrial, WStar] using congrArg Pk hInside
    _ =
        Pk
          ((∇ problem.objective (x k + d k) -
              problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
            (∇ problem.objective (x k) -
              problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
            problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k)) +
          Pk
            (((problem.activeConstraintJacobian (x k) h1231.xStar -
                  problem.activeConstraintJacobian (x k + d k) h1231.xStar)
                (lam k - h1231.lamStar))) := by
                  simp [Pk]

/-- Helper for Chapter12 Corollary 12.3.4: once the fixed-`λ*` Taylor remainder and the
projected Jacobian-variation multiplier term are each `o(‖d k‖)`, the normalized sum from
`projectedStationarityResidual_add_projectedHessianError_eq` is also `o(‖d k‖)`. -/
private lemma sum_isLittleO_of_componentBounds
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hLam :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
            B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar))
    (hFixed :
      (fun k ↦
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((∇ problem.objective (x k + d k) -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
              (∇ problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
              problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k))‖) =o[atTop]
        fun k ↦ ‖d k‖)
    (hVariation :
      (fun k ↦
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (((problem.activeConstraintJacobian (x k) h1231.xStar -
                  problem.activeConstraintJacobian (x k + d k) h1231.xStar)
                (lam k - h1231.lamStar)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    (fun k ↦
      ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          (∇ problem.objective (x k + d k) -
            problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
        problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))‖) =o[atTop]
      fun k ↦ ‖d k‖ := by
  have hComponentSum :
      (fun k ↦
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((∇ problem.objective (x k + d k) -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
              (∇ problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
              problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k))‖ +
          ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
              (((problem.activeConstraintJacobian (x k) h1231.xStar -
                    problem.activeConstraintJacobian (x k + d k) h1231.xStar)
                  (lam k - h1231.lamStar)))‖) =o[atTop]
        fun k ↦ ‖d k‖ :=
    hFixed.add hVariation
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hComponentSum.bound hc, hLam] with k hk hLamk
  have hk' :
      ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((∇ problem.objective (x k + d k) -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
              (∇ problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
              problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k))‖ +
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (((problem.activeConstraintJacobian (x k) h1231.xStar -
                  problem.activeConstraintJacobian (x k + d k) h1231.xStar)
                (lam k - h1231.lamStar)))‖ ≤
        c * ‖d k‖ := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  have hBoundRaw :
      ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (∇ problem.objective (x k + d k) -
              problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
          problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))‖ ≤
        c * ‖d k‖ := by
    -- Rewrite the normalized sum through the algebraic split before applying the triangle
    -- inequality and the two component bounds.
    calc
      ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (∇ problem.objective (x k + d k) -
              problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
          problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))‖ =
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((∇ problem.objective (x k + d k) -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
              (∇ problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
              problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k)) +
          problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (((problem.activeConstraintJacobian (x k) h1231.xStar -
                  problem.activeConstraintJacobian (x k + d k) h1231.xStar)
                (lam k - h1231.lamStar)))‖ := by
              rw [projectedStationarityResidual_add_projectedHessianError_eq
                problem x d B lam h1231 hLamk]
      _ ≤
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((∇ problem.objective (x k + d k) -
                problem.activeConstraintJacobian (x k + d k) h1231.xStar h1231.lamStar) -
              (∇ problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) -
              problem.lagrangianHessianAt h1231.xStar h1231.lamStar (d k))‖ +
          ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
              (((problem.activeConstraintJacobian (x k) h1231.xStar -
                    problem.activeConstraintJacobian (x k + d k) h1231.xStar)
                  (lam k - h1231.lamStar)))‖ := by
            exact norm_add_le _ _
      _ ≤ c * ‖d k‖ := hk'
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hBoundRaw

/-- Helper for Chapter12 Corollary 12.3.4: at the fixed multiplier `λ*`, the active-Jacobian
action agrees with the full constraint-gradient combination because inactive multipliers vanish at
`xStar`. -/
private lemma activeConstraintJacobian_apply_eq_constraintGradientSum
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → Point}
    (x : Point)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    problem.activeConstraintJacobian x h1231.xStar h1231.lamStar =
      ∑ i : Fin m, h1231.lamStar i •
        @gradient ℝ Point _ _ _ _ (problem.constraint i) x := by
  classical
  ext row
  -- Expand the active Jacobian coordinatewise and use that inactive multiplier coordinates are
  -- zero at the KKT point.
  calc
    (problem.activeConstraintJacobian x h1231.xStar h1231.lamStar) row =
        (∑ i : Fin m,
          if i ∈ problem.activeConstraintSet h1231.xStar then
            h1231.lamStar i •
              @gradient ℝ Point _ _ _ _ (problem.constraint i) x
          else
            0) row := by
              simp [StandardPenaltyProblem.activeConstraintJacobian,
                ContinuousLinearMap.smulRight_apply]
    _ =
        (∑ i : Fin m, h1231.lamStar i •
          @gradient ℝ Point _ _ _ _ (problem.constraint i) x) row := by
            refine congrArg (fun v : Point ↦ v row) ?_
            refine Finset.sum_congr rfl ?_
            intro i _
            by_cases hi : i ∈ problem.activeConstraintSet h1231.xStar
            · simp [hi]
            · simp [hi,
                inactiveMultiplier_eq_zero_of_not_active problem h1231.xStar h1231.lamStar
                  inferInstance hi]
    _ =
        (∑ i : Fin m, h1231.lamStar i •
          @gradient ℝ Point _ _ _ _ (problem.constraint i) x) row := by
            simp

/-- Helper for Chapter12 Corollary 12.3.4: the fixed-`λ*` Lagrangian gradient is
`∇f(x) - A(x) λ*` in the active-Jacobian spelling used by this corollary. -/
private lemma gradientLagrangian_eq_objective_sub_activeConstraintJacobian
    (problem : StandardPenaltyProblem n m)
    (x : Point)
    {xSeq : ℕ → Point}
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    gradient (fun y : Point ↦ problem.lagrangian y h1231.lamStar) x =
      gradient problem.objective x -
        problem.activeConstraintJacobian x h1231.xStar h1231.lamStar := by
  let constrained := problem.toConstrainedOptimizationProblem
  have hToLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → Point) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hObjectiveContDiffAt :
      ContDiffAt ℝ 2 problem.objective x :=
    h1231.objective_contDiff.contDiffAt
  have hConstraintContDiffAt (i : Fin m) :
      ContDiffAt ℝ 2 (problem.constraint i) x :=
    (h1231.constraint_contDiff i).contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 2 constrained.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrained.constraint i) x.ofLp := by
    constructor
    · -- The bridge objective is just the original objective precomposed with `WithLp.toLp`.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveContDiffAt.comp x.ofLp hToLp
    · intro i
      -- The bridge constraints are the original constraints precomposed with the same linear map.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintContDiffAt i).comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ constrained.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      constrained.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    constrained.gradient_euclideanLagrangian_eq_objective_sub_sum
      x.ofLp h1231.lamStar.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      constrained.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m, constrained.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      constrained.euclideanLagrangian h1231.lamStar.ofLp =
        fun y : Point ↦ problem.lagrangian y h1231.lamStar := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean Lagrangian directly through the standard-penalty bridge.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, StandardPenaltyProblem.lagrangian_eq]
    simpa [constrained, StandardPenaltyProblem.toConstrainedOptimizationProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the generic Chapter 8 sum into the active-Jacobian owner of this file.
  simpa [activeConstraintJacobian_apply_eq_constraintGradientSum problem x h1231] using hGradientEq

/-- Helper for Chapter12 Corollary 12.3.4: the fixed-multiplier Lagrangian gradient field has the
strict derivative `W(x*, λ*)` at `xStar`, which is the source two-point Taylor owner needed for
the fixed-`λ*` remainder term. -/
private lemma fixedLamStarGradient_hasStrictFDerivAt
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → Point}
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    HasStrictFDerivAt
      (gradient (fun y : Point ↦ problem.lagrangian y h1231.lamStar))
      (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
      h1231.xStar := by
  let lagrangianAt : Point → ℝ := fun y ↦ problem.lagrangian y h1231.lamStar
  have hConstraintSumContDiff :
      ContDiff ℝ 2 (fun y : Point ↦
        ∑ i : Fin m, h1231.lamStar i * problem.constraint i y) := by
    -- The fixed multiplier only scales and sums the `C²` constraint family.
    refine ContDiff.sum fun i _ ↦ ?_
    exact contDiff_const.mul (h1231.constraint_contDiff i)
  have hLagrangianContDiff : ContDiff ℝ 2 lagrangianAt := by
    -- The source `C²` assumptions lift from the objective and constraints to the fixed-`λ*`
    -- Lagrangian.
    simpa [lagrangianAt, StandardPenaltyProblem.lagrangian_eq] using
      h1231.objective_contDiff.sub hConstraintSumContDiff
  have hFDerivContDiffAt :
      ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) h1231.xStar :=
    hLagrangianContDiff.contDiffAt.fderiv_right (by norm_num)
  have hGradientContDiffAt :
      ContDiffAt ℝ 1
        (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ lagrangianAt)
        h1231.xStar := by
    -- The gradient is the Riesz-representative form of the derivative field.
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          h1231.xStar hFDerivContDiffAt
  have hStrictCore :
      HasStrictFDerivAt
        (gradient lagrangianAt)
        (fderiv ℝ (gradient lagrangianAt) h1231.xStar)
        h1231.xStar := by
    exact hGradientContDiffAt.hasStrictFDerivAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hEqDeriv :
      fderiv ℝ (gradient lagrangianAt) h1231.xStar =
        problem.lagrangianHessianAt h1231.xStar h1231.lamStar := by
    ext d i
    -- Normalize the derivative spelling back to the canonical Hessian owner `W(x*, λ*)`.
    exact congrArg (fun v : Point ↦ v i) <| by
      simpa [lagrangianAt] using
        (StandardPenaltyProblem.lagrangianHessianAt_apply
          problem h1231.xStar h1231.lamStar d).symm
  simpa [hEqDeriv] using hStrictCore

/-- Helper for Chapter12 Corollary 12.3.4: the active-constraint nullspace projection is
nonexpansive in norm. -/
private lemma activeConstraintNullspaceProjection_norm_leLocal
    (problem : StandardPenaltyProblem n m)
    (x xStar z : Point) :
    ‖problem.activeConstraintNullspaceProjection x xStar z‖ ≤ ‖z‖ := by
  let K : Submodule ℝ Point :=
    ((problem.activeConstraintJacobian x xStar).adjoint.toLinearMap).ker
  calc
    ‖problem.activeConstraintNullspaceProjection x xStar z‖ = ‖K.starProjection z‖ := by
      have hProjection :
          problem.activeConstraintNullspaceProjection x xStar = K.starProjection := by
        simpa [K] using
          (StandardPenaltyProblem.activeConstraintNullspaceProjection_eq_starProjection
            (problem := problem) (x := x) (xStar := xStar))
      rw [hProjection]
    _ ≤ ‖z‖ := K.norm_starProjection_apply_le z

/-- Helper for Chapter12 Corollary 12.3.4: if the summed numerator
`P_k [∇f(x_k + d_k) - A(x_k + d_k) λ_k] + P_k[(B_k - W(x*, λ*)) d_k]` is `o(‖d k‖)`, then the
projected stationarity-residual and projected Hessian-error ratios have the same limit `0`. -/
private lemma stationarityRatio_iff_hessianRatio_of_sum_isLittleO
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hProjectedStationarityResidualRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0)
    (hSumLittle :
      (fun k ↦
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (∇ problem.objective (x k + d k) -
              problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
          problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    Tendsto
        (sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam)
        atTop
        (nhds (0 : ℝ)) ↔
      Tendsto
        (sqpProjectedHessianErrorRatio
          (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          B
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
          d)
        atTop
        (nhds (0 : ℝ)) := by
  let stationarityVector : ℕ → Point :=
    fun k ↦
      problem.activeConstraintNullspaceProjection (x k) h1231.xStar
        (∇ problem.objective (x k + d k) -
          problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k))
  let hessianVector : ℕ → Point :=
    fun k ↦
      problem.activeConstraintNullspaceProjection (x k) h1231.xStar
        ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))
  let stationarityRatio :=
    sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam
  let hessianRatio :=
    sqpProjectedHessianErrorRatio
      (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
      B
      (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
      d
  have hNormZeroCompat :
      ∀ᶠ k in atTop,
        ‖d k‖ = 0 →
          ‖stationarityVector k + hessianVector k‖ = 0 := by
    filter_upwards [hProjectedStationarityResidualRatioDenominator_ne] with k hk hkNorm
    exact False.elim (hk hkNorm)
  have hSumRatioZero :
      Tendsto (fun k ↦ ‖stationarityVector k + hessianVector k‖ / ‖d k‖)
        atTop
        (nhds (0 : ℝ)) :=
    (Asymptotics.isLittleO_iff_tendsto' hNormZeroCompat).mp hSumLittle
  have hRatioDiffBound :
      ∀ᶠ k in atTop,
        |stationarityRatio k - hessianRatio k| ≤
          ‖stationarityVector k + hessianVector k‖ / ‖d k‖ := by
    filter_upwards [hProjectedStationarityResidualRatioDenominator_ne] with k hk
    have hden_pos : 0 < ‖d k‖ :=
      lt_of_le_of_ne (norm_nonneg _) hk.symm
    have hnorm :
        |‖stationarityVector k‖ - ‖hessianVector k‖| ≤
          ‖stationarityVector k + hessianVector k‖ := by
      simpa [sub_eq_add_neg] using
        (abs_norm_sub_norm_le (stationarityVector k) (-hessianVector k))
    have hQuot :
        stationarityRatio k - hessianRatio k =
          (‖stationarityVector k‖ - ‖hessianVector k‖) / ‖d k‖ := by
      dsimp [stationarityRatio, hessianRatio, stationarityVector, hessianVector]
      rw [sqpProjectedStationarityResidualRatio_apply, sqpProjectedHessianErrorRatio_apply]
      field_simp [hk]
    calc
      |stationarityRatio k - hessianRatio k| =
          |‖stationarityVector k‖ - ‖hessianVector k‖| / ‖d k‖ := by
            rw [hQuot, abs_div, abs_of_pos hden_pos]
      _ ≤ ‖stationarityVector k + hessianVector k‖ / ‖d k‖ := by
            exact div_le_div_of_nonneg_right hnorm hden_pos.le
  have hAbsDiffZero :
      Tendsto (fun k ↦ |stationarityRatio k - hessianRatio k|) atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ abs_nonneg _) hRatioDiffBound hSumRatioZero
  have hDiffZero :
      Tendsto (fun k ↦ stationarityRatio k - hessianRatio k) atTop (nhds (0 : ℝ)) := by
    exact tendsto_zero_iff_norm_tendsto_zero.2 <| by
      simpa [Real.norm_eq_abs] using hAbsDiffZero
  constructor
  · intro hStationarity
    have hTailRaw :
        Tendsto
          (fun k ↦
            sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam k -
              (stationarityRatio k - hessianRatio k))
          atTop
          (nhds (0 : ℝ)) := by
      simpa using hStationarity.sub hDiffZero
    have hEq :
        (fun k ↦
          sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam k -
            (stationarityRatio k - hessianRatio k)) =ᶠ[atTop]
          hessianRatio := by
      exact Filter.Eventually.of_forall fun k ↦ by ring
    exact Filter.Tendsto.congr' hEq hTailRaw
  · intro hHessian
    have hTailRaw :
        Tendsto
          (fun k ↦
            (stationarityRatio k - hessianRatio k) +
              sqpProjectedHessianErrorRatio
                (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                B
                (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
                d
                k)
          atTop
          (nhds (0 : ℝ)) := by
      simpa using hDiffZero.add hHessian
    have hEq :
        (fun k ↦
          (stationarityRatio k - hessianRatio k) +
            sqpProjectedHessianErrorRatio
              (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
              B
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
              d
              k) =ᶠ[atTop]
          stationarityRatio := by
      exact Filter.Eventually.of_forall fun k ↦ by ring
    exact Filter.Tendsto.congr' hEq hTailRaw

open Asymptotics

private lemma project_increment
    (p : StandardPenaltyProblem n m) (x d : ℕ → Point) (a : Point)
    {r : ℕ → Point} (h : r =o[atTop] d) :
    (fun k ↦ ‖p.activeConstraintNullspaceProjection (x k) a (r k)‖) =o[atTop]
        fun k ↦ ‖d k‖ := by
  have hproj : (fun k ↦ p.activeConstraintNullspaceProjection (x k) a (r k)) =O[atTop] r :=
    isBigO_of_le _ (fun _ => activeConstraintNullspaceProjection_norm_leLocal _ _ _ _)
  exact (hproj.trans_isLittleO h).norm_left.norm_right

/-- The active columns of the moving Jacobian change by O(‖d‖). Multiplication
by the respective multiplier errors therefore gives o(‖d‖), as in (12.3.25). -/
private lemma jacobian_variation
    (p : StandardPenaltyProblem n m) (x d : ℕ → Point) (lam : ℕ → Multiplier)
    (h : HasSqpSuperlinearConvergenceAssumptions p x)
    (hd : Tendsto d atTop (nhds 0)) (hl : ∀ i ∈ p.activeConstraintSet h.xStar,
      Tendsto (fun k => lam k i) atTop (nhds (h.lamStar i))) :
    (fun k ↦ (p.activeConstraintJacobian (x k) h.xStar -
      p.activeConstraintJacobian (x k + d k) h.xStar) (lam k - h.lamStar)) =o[atTop] d := by
  classical
  let term (i : Fin m) (k : ℕ) : Point :=
    if i ∈ p.activeConstraintSet h.xStar then
      (lam k - h.lamStar) i •
        (∇ (p.constraint i) (x k) - ∇ (p.constraint i) (x k + d k))
    else 0
  have hterm (i : Fin m) (_ : i ∈ Finset.univ) : term i =o[atTop] d := by
    by_cases hi : i ∈ p.activeConstraintSet h.xStar
    · have hfd : ContDiffAt ℝ 1 (fderiv ℝ (p.constraint i)) h.xStar :=
        (h.constraint_contDiff i).contDiffAt.fderiv_right (by norm_num)
      have hg : ContDiffAt ℝ 1 (gradient (p.constraint i)) h.xStar :=
        (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
          h.xStar hfd
      have hc : Tendsto (fun k ↦ (lam k - h.lamStar) i) atTop (nhds 0) := by
        simpa using (hl i hi).sub_const (h.lamStar i)
      simpa only [term, if_pos hi] using
        (hg.hasStrictFDerivAt (by norm_num)).smul_sub_isLittleO_step h.tendsto_xSeq hd hc
    · simp [term, hi]
  refine (IsLittleO.sum hterm).congr ?_ (fun _ ↦ rfl)
  intro k
  simp only [ContinuousLinearMap.sub_apply, StandardPenaltyProblem.activeConstraintJacobian,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ p.activeConstraintSet h.xStar <;>
    simp [term, hi, smul_sub, ContinuousLinearMap.smulRight_apply]


private lemma projectedStationarityResidual_add_projectedHessianError_isLittleO
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hd : Tendsto d atTop (nhds 0))
    (hl : ∀ i ∈ problem.activeConstraintSet h1231.xStar,
      Tendsto (fun k => lam k i) atTop (nhds (h1231.lamStar i)))
    (hLam :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
            B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar)) :
    (fun k ↦
      ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          (∇ problem.objective (x k + d k) -
            problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
        problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))‖) =o[atTop]
      fun k ↦ ‖d k‖ := by
  refine sum_isLittleO_of_componentBounds problem x d B lam h1231 hLam ?_ ?_
  · apply project_increment
    have ht := (fixedLamStarGradient_hasStrictFDerivAt problem h1231).isLittleO_step
      h1231.tendsto_xSeq hd
    exact ht.congr (fun k ↦ by
      rw [gradientLagrangian_eq_objective_sub_activeConstraintJacobian problem _ h1231,
          gradientLagrangian_eq_objective_sub_activeConstraintJacobian problem _ h1231])
      (fun _ ↦ rfl)
  · exact project_increment problem x d h1231.xStar
      (jacobian_variation problem x d lam h1231 hd hl)

/-- Helper for Chapter12 Corollary 12.3.4: rewrite the eventual SQP multiplier equation into the
centered `λ_k - λ*` form used by the projected stationarity comparison lemmas. -/
private lemma centeredMultiplierEquation_of_eventualMultiplierEquationLocal
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hLam :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) + B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k)) :
    ∀ᶠ k in atTop,
      ∇ problem.objective (x k) -
          problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
          B k (d k) =
        problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar) := by
  -- Recenter the multiplier identity once so the final theorem can reuse the stationarity API
  -- without repeating the algebraic transport.
  filter_upwards [hLam] with k hk
  calc
    ∇ problem.objective (x k) -
        problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
        B k (d k) =
      (∇ problem.objective (x k) + B k (d k)) -
        problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar := by
          abel
    _ =
      problem.activeConstraintJacobian (x k) h1231.xStar (lam k) -
        problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar := by
          rw [hk]
    _ =
      problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar) := by
          rw [ContinuousLinearMap.map_sub]

/-- sun_yuan_otm_ch12_corollary_12_3_4_0546
Chapter12 Corollary 12.3.4: under the assumptions of Theorem 12.3.3, if `lam` is a convergent eventual
SQP multiplier sequence for the same subproblems, satisfying
`∀ᶠ k in atTop, ∇ f(x_k) + B_k d_k = A(x_k) λ_k`, the steps tend to zero and the active multipliers tend to their values at λ*, then the superlinear
step condition `(12.3.11)` is equivalent to the projected stationarity-residual limit
`(12.3.27)`. -/
theorem iff_projectedStationarityResidualRatio_tendsto_zero
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hd : Tendsto d atTop (nhds 0))
    (hl : ∀ i ∈ problem.activeConstraintSet h1231.xStar,
      Tendsto (fun k => lam k i) atTop (nhds (h1231.lamStar i)))
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          ∇ problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedStationarityResidualRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0)
    (hLam :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) + B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k)) :
    HasSuperlinearlyConvergentStep x d h1231.xStar ↔
      Tendsto
        (sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam)
        atTop
        (nhds (0 : ℝ)) := by
  have hLamCentered :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
            B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k - h1231.lamStar) := by
    -- Reuse the centered multiplier bridge before applying the ratio-comparison theorem surface.
    exact
      centeredMultiplierEquation_of_eventualMultiplierEquationLocal
        problem x d B lam h1231 hLam
  have hHessianIff :
      HasSuperlinearlyConvergentStep x d h1231.xStar ↔
        Tendsto
          (sqpProjectedHessianErrorRatio
            (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            B
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
            d)
          atTop
          (nhds (0 : ℝ)) :=
    -- Route correction: use the imported Chapter 12 theorem directly here instead of keeping the
    -- corollary-local wrapper on the critical theorem surface.
    HasSuperlinearlyConvergentStep.iff_projectedHessianErrorRatio_tendsto_zero
      problem x d B h1231 hBselfAdjoint hAssumption1232
      hStepRatioDenominator_ne hProjectedStationarityResidualRatioDenominator_ne
  have hSumLittle :
      (fun k ↦
        ‖problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            (∇ problem.objective (x k + d k) -
              problem.activeConstraintJacobian (x k + d k) h1231.xStar (lam k)) +
          problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))‖) =o[atTop]
        fun k ↦ ‖d k‖ :=
    projectedStationarityResidual_add_projectedHessianError_isLittleO
      problem x d B lam h1231 hd hl hLamCentered
  have hRatioIff :
      Tendsto
          (sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam)
          atTop
          (nhds (0 : ℝ)) ↔
        Tendsto
          (sqpProjectedHessianErrorRatio
            (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            B
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
            d)
          atTop
          (nhds (0 : ℝ)) :=
    stationarityRatio_iff_hessianRatio_of_sum_isLittleO
      problem x d B lam h1231
      hProjectedStationarityResidualRatioDenominator_ne hSumLittle
  -- Compose the local ratio comparison with the already-proved Hessian-ratio equivalence.
  exact hHessianIff.trans hRatioIff.symm

end HasSuperlinearlyConvergentStep

notation "hasSuperlinearlyConvergentStep_iff_projectedStationarityResidualRatio_tendsto_zero" =>
  HasSuperlinearlyConvergentStep.iff_projectedStationarityResidualRatio_tendsto_zero

end Chapter12Corollary1234
