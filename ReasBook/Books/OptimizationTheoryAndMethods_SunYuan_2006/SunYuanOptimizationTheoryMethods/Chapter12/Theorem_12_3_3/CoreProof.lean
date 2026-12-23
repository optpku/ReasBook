/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_2
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_3_3.ActiveProjection

noncomputable section

open Filter

section Chapter12Theorem1233

variable {n m : ℕ}

namespace HasSuperlinearlyConvergentStep

/-- Helper for Chapter12 Theorem 12.3.3: whenever `‖x k - xStar‖ ≠ 0`, the deviation of the
step-length ratio `‖d k‖ / ‖x k - xStar‖` from `1` is bounded by the source SQP step ratio
`‖x k + d k - xStar‖ / ‖x k - xStar‖`. -/
private lemma stepNormRatioDeviation_le_sqpStepErrorRatio
    {E : Type*} [NormedAddCommGroup E]
    (x d : ℕ → E) (xStar : E) {k : ℕ}
    (hk : ‖x k - xStar‖ ≠ 0) :
    ‖(‖d k‖ / ‖x k - xStar‖) - 1‖ ≤ sqpStepErrorRatio x d xStar k := by
  have hk_pos : 0 < ‖x k - xStar‖ :=
    lt_of_le_of_ne (norm_nonneg _) hk.symm
  have hnormDiff :
      |‖d k‖ - ‖x k - xStar‖| ≤ ‖x k + d k - xStar‖ := by
    -- Rewrite the denominator norm through the reversed difference so the textbook residual
    -- becomes the direct norm-difference majorant.
    calc
      |‖d k‖ - ‖x k - xStar‖| = |‖d k‖ - ‖xStar - x k‖| := by
        rw [norm_sub_rev]
      _ ≤ ‖d k - (xStar - x k)‖ := abs_norm_sub_norm_le (d k) (xStar - x k)
      _ = ‖x k + d k - xStar‖ := by
        simp [sub_eq_add_neg, add_assoc, add_left_comm]
  -- Normalize the ratio difference into a single quotient before dividing the bound by the
  -- positive denominator `‖x k - xStar‖`.
  calc
    ‖(‖d k‖ / ‖x k - xStar‖) - 1‖
        = |‖d k‖ - ‖x k - xStar‖| / ‖x k - xStar‖ := by
            rw [Real.norm_eq_abs]
            have hratio :
                ‖d k‖ / ‖x k - xStar‖ - 1 =
                  (‖d k‖ - ‖x k - xStar‖) / ‖x k - xStar‖ := by
              field_simp [hk]
            rw [hratio, abs_div, abs_of_pos hk_pos]
    _ ≤ ‖x k + d k - xStar‖ / ‖x k - xStar‖ := by
          exact div_le_div_of_nonneg_right hnormDiff hk_pos.le
    _ = sqpStepErrorRatio x d xStar k := rfl

/-- Helper for Chapter12 Theorem 12.3.3: a superlinearly convergent SQP step forces the step
norm ratio `‖d k‖ / ‖x k - xStar‖` to converge to `1` along every tail where
`‖x k - xStar‖ ≠ 0`. -/
private lemma stepNormRatio_tendsto_one_of_superlinearStep
    {E : Type*} [NormedAddCommGroup E]
    (x d : ℕ → E) (xStar : E)
    (hStep : HasSuperlinearlyConvergentStep x d xStar)
    (hStepRatioDenominator_ne : ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0) :
    Tendsto (fun k ↦ ‖d k‖ / ‖x k - xStar‖) atTop (nhds 1) := by
  have hDiffNorm :
      Tendsto (fun k ↦ ‖(‖d k‖ / ‖x k - xStar‖) - 1‖) atTop (nhds (0 : ℝ)) := by
    -- Squeeze the ratio deviation between `0` and the known SQP step ratio.
    refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_ hStep
    filter_upwards [hStepRatioDenominator_ne] with k hk
    exact stepNormRatioDeviation_le_sqpStepErrorRatio x d xStar hk
  have hDiff :
      Tendsto (fun k ↦ (‖d k‖ / ‖x k - xStar‖) - 1) atTop (nhds (0 : ℝ)) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hDiffNorm
  -- Add back the constant `1` after the deviation term has been shown to vanish.
  simpa [sub_eq_add_neg, add_assoc] using
    hDiff.add (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1))

/-- Helper for Chapter12 Theorem 12.3.3: adding any nullspace direction to an SQP solution keeps
the linearized constraints feasible because the adjoint Jacobian vanishes on that direction. -/
private lemma sqpSolution_feasible_add_nullspace
    {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
    [CompleteSpace Multiplier]
    {g : Point} {B : Point →L[ℝ] Point}
    {A : Multiplier →L[ℝ] Point} {cHat : Multiplier} {d z : Point}
    (hSol : isSqpSubproblemSolution g B A cHat d)
    (hz : A.adjoint z = 0)
    (t : ℝ) :
    satisfiesSqpLinearizedConstraints A cHat (d + t • z) := by
  -- Feasibility is affine, so the nullspace direction contributes no adjoint residual.
  rw [satisfiesSqpLinearizedConstraints_iff]
  calc
    A.adjoint (d + t • z) = A.adjoint d + t • A.adjoint z := by
      simp
    _ = -cHat + t • 0 := by rw [hSol.feasible, hz]
    _ = -cHat := by simp

/-- Helper for Chapter12 Theorem 12.3.3: along a feasible nullspace line, the SQP quadratic
model increment separates into the linear residual `⟪g + B d, z⟫` and the quadratic curvature
term. -/
private lemma sqpSubproblemObjective_increment_eq
    {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
    [CompleteSpace Multiplier]
    (g : Point) (B : Point →L[ℝ] Point) (d z : Point) (t : ℝ)
    (hB : IsSelfAdjoint B) :
    sqpSubproblemObjective g B (d + t • z) - sqpSubproblemObjective g B d =
      t * inner ℝ (g + B d) z +
        (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ z (B z) := by
  have hsymm : inner ℝ (B d) z = inner ℝ d (B z) :=
    hB.isSymmetric d z
  have hsymm' : inner ℝ z (B d) = inner ℝ d (B z) := by
    rw [real_inner_comm]
    exact hsymm
  -- Expand the quadratic model on the affine line and merge the mixed Hessian terms using
  -- self-adjointness of `B`.
  simp [sqpSubproblemObjective_eq, inner_add_left, inner_add_right, real_inner_smul_left,
    inner_smul_right, ContinuousLinearMap.map_add, hsymm, hsymm']
  ring

/-- Helper for Chapter12 Theorem 12.3.3: an SQP minimizer is exactly stationary along every
feasible nullspace line, so the residual `g + B d` is orthogonal to each direction annihilated by
`Aᵀ`. -/
private lemma nullspaceResidual_inner_eq_zero_of_sqpSolution
    {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
    [CompleteSpace Multiplier]
    {g : Point} {B : Point →L[ℝ] Point}
    {A : Multiplier →L[ℝ] Point} {cHat : Multiplier} {d z : Point}
    (hB : IsSelfAdjoint B)
    (hSol : isSqpSubproblemSolution g B A cHat d)
    (hz : A.adjoint z = 0) :
    inner ℝ (g + B d) z = 0 := by
  set a : ℝ := inner ℝ (g + B d) z
  set q : ℝ := inner ℝ z (B z)
  have hpoly :
      ∀ t : ℝ, 0 ≤ t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q := by
    intro t
    -- Compare the minimizer `d` against the whole feasible nullspace line `d + t z`.
    have hfeasible : satisfiesSqpLinearizedConstraints A cHat (d + t • z) :=
      sqpSolution_feasible_add_nullspace hSol hz t
    have hminimal :
        sqpSubproblemObjective g B d ≤ sqpSubproblemObjective g B (d + t • z) :=
      hSol.objective_le (d + t • z) hfeasible
    have hincrement :
        sqpSubproblemObjective g B (d + t • z) - sqpSubproblemObjective g B d =
          t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q := by
      simpa [a, q] using
        (sqpSubproblemObjective_increment_eq
          (Point := Point) (Multiplier := Multiplier) g B d z t hB)
    have hnonneg :
        0 ≤ sqpSubproblemObjective g B (d + t • z) - sqpSubproblemObjective g B d := by
      linarith
    simpa [hincrement] using hnonneg
  by_contra ha
  let t : ℝ := -a / (|q| + 1)
  have ht_sq_nonneg : 0 ≤ t ^ (2 : ℕ) := sq_nonneg t
  have hquad_le_abs :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * q ≤
        t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| := by
    nlinarith [le_abs_self q, ht_sq_nonneg]
  have hden_pos : 0 < |q| + 1 := by
    positivity
  have habs_expr :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| =
        -(a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) := by
    dsimp [t]
    field_simp [hden_pos.ne']
    ring
  have hstrict :
      t * a + (1 / 2 : ℝ) * t ^ (2 : ℕ) * |q| < 0 := by
    rw [habs_expr]
    have ha_sq_pos : 0 < a ^ (2 : ℕ) := by
      nlinarith [sq_pos_of_ne_zero ha]
    have hnum_pos : 0 < a ^ (2 : ℕ) * (|q| + 2) := by
      positivity
    have hdiv_pos : 0 < (a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) := by
      positivity
    have hrewrite :
        -(a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ)) =
            -((a ^ (2 : ℕ) * (|q| + 2)) / (2 * (|q| + 1) ^ (2 : ℕ))) := by
      ring
    rw [hrewrite]
    nlinarith
  exact (not_lt_of_ge (hpoly t)) (lt_of_le_of_lt hquad_le_abs hstrict)

/-- Helper for Chapter12 Theorem 12.3.3: in Euclidean coordinates, the Fréchet derivative of a
constraint evaluated on `p` is the dot product against the constraint gradient at the base
point. -/
private lemma fderiv_constraint_eq_dotProduct_gradient
    (problem : StandardPenaltyProblem n m)
    (x : EuclideanSpace ℝ (Fin n))
    (i : Fin m)
    (p : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (problem.constraint i) x p =
      dotProduct p
        (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
  have hfrechet :
      fderiv ℝ (problem.constraint i) x =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply
      (fderiv ℝ (problem.constraint i) x)).symm
  -- Normalize the scalar derivative through `toDual`, then convert the real inner product to
  -- the coordinate dot product used by the active-Jacobian API.
  calc
    fderiv ℝ (problem.constraint i) x p =
        inner ℝ
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) p := by
            exact congrArg
              (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T p) hfrechet
    _ =
        inner ℝ p
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
            rw [real_inner_comm]
    _ =
        dotProduct p
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct_comm]

/-- Helper for Chapter12 Theorem 12.3.3: at the fixed multiplier `λ*`, the active-Jacobian action
agrees with the full constraint-gradient combination because inactive multipliers vanish at
`xStar`. -/
private lemma activeConstraintJacobian_apply_eq_constraintGradientSum
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    problem.activeConstraintJacobian x h1231.xStar h1231.lamStar =
      ∑ i : Fin m, h1231.lamStar i •
        @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x := by
  classical
  ext row
  -- Expand the active Jacobian coordinatewise and use that inactive multiplier coordinates are
  -- zero at the KKT point.
  calc
    (problem.activeConstraintJacobian x h1231.xStar h1231.lamStar) row =
        (∑ i : Fin m,
          if i ∈ problem.activeConstraintSet h1231.xStar then
            h1231.lamStar i •
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x
          else
            0) row := by
              simp [StandardPenaltyProblem.activeConstraintJacobian,
                ContinuousLinearMap.smulRight_apply]
    _ =
        (∑ i : Fin m, h1231.lamStar i •
          @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) row := by
            refine congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v row) ?_
            refine Finset.sum_congr rfl ?_
            intro i _
            by_cases hi : i ∈ problem.activeConstraintSet h1231.xStar
            · simp [hi]
            · simp [hi,
                inactiveMultiplier_eq_zero_of_not_active problem h1231.xStar h1231.lamStar
                  (h_multiplier := inferInstance) hi]
    _ =
        (∑ i : Fin m, h1231.lamStar i •
          @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x) row := by
            simp

/-- Helper for Chapter12 Theorem 12.3.3: the fixed-`λ*` Lagrangian gradient is
`∇f(x) - A(x) λ*` in the active-Jacobian spelling used by this file. -/
private lemma gradient_lagrangian_eq_objective_sub_activeConstraintJacobian
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian y h1231.lamStar) x =
      gradient problem.objective x -
        problem.activeConstraintJacobian x h1231.xStar h1231.lamStar := by
  let constrained := problem.toConstrainedOptimizationProblem
  have hToLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 2 constrained.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrained.constraint i) x.ofLp := by
    constructor
    · -- The bridge objective is just the original objective precomposed with `WithLp.toLp`.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        h1231.objective_contDiff.contDiffAt.comp x.ofLp hToLp
    · intro i
      -- The bridge constraints are the original constraints precomposed with the same linear map.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (h1231.constraint_contDiff i).contDiffAt.comp x.ofLp hToLp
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
        fun y : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian y h1231.lamStar := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean Lagrangian directly through the standard-penalty bridge.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, StandardPenaltyProblem.lagrangian_eq]
    simp [constrained, StandardPenaltyProblem.toConstrainedOptimizationProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the generic Chapter 8 sum into the active-Jacobian owner of this file.
  simpa [activeConstraintJacobian_apply_eq_constraintGradientSum problem x h1231] using hGradientEq

/-- Helper for Chapter12 Theorem 12.3.3: the fixed-`λ*` Lagrangian-gradient Taylor remainder is
little-`o` of the iterate error. -/
private lemma lagrangianResidual_isLittleO_iterateError
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    (fun k ↦
      ‖gradient problem.objective (x k) -
          problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar -
          problem.lagrangianHessianAt h1231.xStar h1231.lamStar
            (x k - h1231.xStar)‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖ := by
  let lagrangianAt : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ problem.lagrangian y h1231.lamStar
  have hGradientDiffAt : DifferentiableAt ℝ (gradient lagrangianAt) h1231.xStar := by
    have hConstraintSumContDiff :
        ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin m, h1231.lamStar i * problem.constraint i y) := by
      -- The fixed multiplier only scales and sums the `C²` constraint family.
      refine ContDiff.sum fun i _ ↦ ?_
      exact contDiff_const.mul (h1231.constraint_contDiff i)
    have hLagrangianContDiff : ContDiff ℝ 2 lagrangianAt := by
      -- The fixed-`λ*` Lagrangian inherits the source `C²` regularity.
      simpa [lagrangianAt, StandardPenaltyProblem.lagrangian_eq] using
        h1231.objective_contDiff.sub hConstraintSumContDiff
    have hFDerivContDiffAt :
        ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) h1231.xStar :=
      hLagrangianContDiff.contDiffAt.fderiv_right (by norm_num)
    have hGradientContDiffAt :
        ContDiffAt ℝ 1
          (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm) ∘
            fderiv ℝ lagrangianAt)
          h1231.xStar := by
      -- A `C²` scalar field has a continuous derivative, and the Riesz map converts it to the
      -- gradient field.
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm)).contDiffAt.comp
            h1231.xStar hFDerivContDiffAt
    change DifferentiableAt ℝ
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm) ∘
        fderiv ℝ lagrangianAt)
      h1231.xStar
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  have hGradientDeriv :
      HasFDerivAt
        (gradient lagrangianAt)
        (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
        h1231.xStar := by
    -- Normalize the derivative spelling through `fderiv` and then rewrite it as `W(x*, λ*)`.
    refine hGradientDiffAt.hasFDerivAt.congr_fderiv ?_
    ext d i
    change
      ((problem.lagrangianHessianAt h1231.xStar h1231.lamStar) d) i =
        ((fderiv ℝ (gradient lagrangianAt) h1231.xStar) d) i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) <|
      by simpa [lagrangianAt] using
        (StandardPenaltyProblem.lagrangianHessianAt_apply
          problem h1231.xStar h1231.lamStar d)
  have hStationary :
      gradient lagrangianAt h1231.xStar = 0 := by
    -- KKT stationarity kills the constant term in the first-order remainder.
    simpa [lagrangianAt] using h1231.isSqpLagrangeMultiplier.stationarity
  have hRemainderNhds :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        gradient lagrangianAt y - gradient lagrangianAt h1231.xStar -
          problem.lagrangianHessianAt h1231.xStar h1231.lamStar
            (y - h1231.xStar)) =o[nhds h1231.xStar]
        fun y : EuclideanSpace ℝ (Fin n) ↦ y - h1231.xStar := by
    -- Use the Fréchet derivative remainder once at `xStar`.
    simpa [lagrangianAt] using hGradientDeriv.isLittleO
  have hRemainderAtTop :
      (fun k ↦
        gradient lagrangianAt (x k) - gradient lagrangianAt h1231.xStar -
          problem.lagrangianHessianAt h1231.xStar h1231.lamStar
            (x k - h1231.xStar)) =o[atTop]
        fun k ↦ x k - h1231.xStar := by
    -- Reindex the local remainder along the iterate sequence converging to `xStar`.
    refine (hRemainderNhds.comp_tendsto h1231.tendsto_xSeq).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hRewrite :
      ∀ k,
        gradient lagrangianAt (x k) - gradient lagrangianAt h1231.xStar -
            problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k - h1231.xStar) =
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar -
            problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k - h1231.xStar) := by
    intro k
    -- Rewrite the fixed-`λ*` Lagrangian gradient in the active-Jacobian spelling and then remove
    -- the base-point gradient by stationarity.
    rw [hStationary]
    simpa [lagrangianAt] using
      gradient_lagrangian_eq_objective_sub_activeConstraintJacobian
        problem (x k) h1231
  exact ((hRemainderAtTop.congr hRewrite (fun _ ↦ rfl)).norm_left.norm_right)

/-- Helper for Chapter12 Theorem 12.3.3: the active-value vector vanishes at the KKT point
`xStar`. -/
private lemma activeConstraintValues_eq_zero_at_xStar
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    problem.activeConstraintValues h1231.xStar h1231.xStar = 0 := by
  classical
  ext i
  by_cases hi : i ∈ problem.activeConstraintSet h1231.xStar
  · -- Active equality constraints are feasible equalities, and active inequalities vanish by
    -- definition of the active set at `xStar`.
    rw [problem.activeConstraintValues_of_mem_activeConstraintSet h1231.xStar h1231.xStar hi]
    rcases (problem.mem_activeConstraintSet_iff h1231.xStar i).1 hi with hi_eq | ⟨_, hi_zero⟩
    · exact h1231.isSqpLagrangeMultiplier.feasible_eq i hi_eq
    · exact hi_zero
  · -- Inactive coordinates are identically zero in the packed active-value vector.
    rw [problem.activeConstraintValues_of_not_mem_activeConstraintSet h1231.xStar h1231.xStar hi]
    simp

/-- Helper for Chapter12 Theorem 12.3.3: the derivative of the packed active-value map at
`xStar` is the adjoint active Jacobian `A(xStar)ᵀ`. -/
private lemma activeConstraintValues_hasFDerivAt_activeConstraintJacobianAdjoint
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        problem.activeConstraintValues y h1231.xStar)
      ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint)
      h1231.xStar := by
  classical
  let coordDeriv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦
      if i ∈ problem.activeConstraintSet h1231.xStar then
        fderiv ℝ (problem.constraint i) h1231.xStar
      else
        0
  have hCoord :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          fun i : Fin m ↦
            if i ∈ problem.activeConstraintSet h1231.xStar then
              problem.constraint i y
            else
              0)
        coordDeriv
        h1231.xStar := by
    -- Differentiate the packed coordinate family one coordinate at a time.
    rw [hasFDerivAt_pi]
    intro i
    by_cases hi : i ∈ problem.activeConstraintSet h1231.xStar
    · have hGrad :
          HasGradientAt (problem.constraint i)
            (gradient (problem.constraint i) h1231.xStar) h1231.xStar := by
        exact
          ((h1231.constraint_contDiff i).contDiffAt.differentiableAt
            (by norm_num)).hasGradientAt
      have hFDeriv :
          fderiv ℝ (problem.constraint i) h1231.xStar =
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
              (gradient (problem.constraint i) h1231.xStar) := by
        simpa using hGrad.hasFDerivAt.fderiv
      simpa [coordDeriv, hi] using hGrad.hasFDerivAt.congr_fderiv hFDeriv.symm
    · simpa [coordDeriv, hi] using
        (hasFDerivAt_const
          (c := (0 : ℝ))
          (x := h1231.xStar))
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦
          if i ∈ problem.activeConstraintSet h1231.xStar then
            problem.constraint i h1231.xStar
          else
            0) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦
      if i ∈ problem.activeConstraintSet h1231.xStar then
        problem.constraint i h1231.xStar
      else
        0)
  have hComp :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          problem.activeConstraintValues y h1231.xStar)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv)
        h1231.xStar := by
    -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
    have hValuesEq :
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          problem.activeConstraintValues y h1231.xStar) =
          ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
            fun y : EuclideanSpace ℝ (Fin n) ↦
              fun i : Fin m ↦
                if i ∈ problem.activeConstraintSet h1231.xStar then
                  problem.constraint i y
                else
                  0) := by
      funext y
      ext i
      simp [StandardPenaltyProblem.activeConstraintValues]
    simpa [hValuesEq] using hToLp.comp h1231.xStar hCoord
  have hDerivEq :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv) =
        (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint := by
    -- Rewrite the packaged derivative coordinatewise using the active-Jacobian adjoint formulas.
    ext p i
    by_cases hi : i ∈ problem.activeConstraintSet h1231.xStar
    · calc
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
              coordDeriv) p) i
            = (fderiv ℝ (problem.constraint i) h1231.xStar) p := by
                simp [coordDeriv, hi]
        _ =
            dotProduct p
              (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                h1231.xStar) := by
                  rw [fderiv_constraint_eq_dotProduct_gradient]
        _ =
            ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p) i := by
              symm
              exact
                problem.activeConstraintJacobian_adjoint_apply_of_mem_activeConstraintSet
                  h1231.xStar h1231.xStar p hi
    · calc
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
              coordDeriv) p) i
            = 0 := by
                simp [coordDeriv, hi]
        _ =
            ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p) i := by
              symm
              exact
                problem.activeConstraintJacobian_adjoint_apply_of_not_mem_activeConstraintSet
                  h1231.xStar h1231.xStar p hi
  exact hComp.congr_fderiv hDerivEq

/-- Helper for Chapter12 Theorem 12.3.3: the fixed-`xStar` Taylor remainder for the packed
active-value vector is little-`o` of the iterate error. -/
private lemma activeConstraintValues_starLinearization_isLittleO_iterateError
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    (fun k ↦
      ‖problem.activeConstraintValues (x k) h1231.xStar -
          ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint
            (x k - h1231.xStar))‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖ := by
  have hDeriv :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          problem.activeConstraintValues y h1231.xStar)
        ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint)
        h1231.xStar :=
    activeConstraintValues_hasFDerivAt_activeConstraintJacobianAdjoint problem h1231
  have hRemainderNhds :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        problem.activeConstraintValues y h1231.xStar -
          problem.activeConstraintValues h1231.xStar h1231.xStar -
          (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint
            (y - h1231.xStar)) =o[nhds h1231.xStar]
        fun y : EuclideanSpace ℝ (Fin n) ↦ y - h1231.xStar := by
    -- Use the derivative remainder once at the KKT point.
    simpa using hDeriv.isLittleO
  have hRemainderAtTop :
      (fun k ↦
        problem.activeConstraintValues (x k) h1231.xStar -
          problem.activeConstraintValues h1231.xStar h1231.xStar -
          (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint
            (x k - h1231.xStar)) =o[atTop]
        fun k ↦ x k - h1231.xStar := by
    -- Reindex the local Taylor remainder along the iterate sequence.
    refine (hRemainderNhds.comp_tendsto h1231.tendsto_xSeq).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  -- Feasibility at `xStar` removes the constant term in the remainder.
  simpa [activeConstraintValues_eq_zero_at_xStar problem h1231] using
    hRemainderAtTop.norm_left.norm_right

/-- Helper for Chapter12 Theorem 12.3.3: each constraint gradient is continuous at `xStar`
because the source assumptions provide `C²` regularity. -/
private lemma constraintGradient_continuousAt
    (problem : StandardPenaltyProblem n m)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem xSeq)
    (i : Fin m) :
    ContinuousAt (gradient (problem.constraint i)) h1231.xStar := by
  have hFderivContDiffAt :
      ContDiffAt ℝ 0 (fderiv ℝ (problem.constraint i)) h1231.xStar :=
    (h1231.constraint_contDiff i).contDiffAt.fderiv_right (by norm_num)
  have hGradientContDiffAt :
      ContDiffAt ℝ 0
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm) ∘
          fderiv ℝ (problem.constraint i))
        h1231.xStar := by
    -- Convert continuity of the Fréchet derivative into continuity of the gradient field
    -- through the Riesz isomorphism on the Euclidean space.
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm)).contDiffAt.comp
          h1231.xStar hFderivContDiffAt
  change ContinuousAt
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm) ∘
      fderiv ℝ (problem.constraint i))
    h1231.xStar
  exact hGradientContDiffAt.continuousAt

/-- Helper for Chapter12 Theorem 12.3.3: `activePart problem xStar μ` keeps the active
coordinates of `μ` and zeros the inactive ones. -/
private def activePart
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  let _ :
      DecidablePred (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) :=
    Classical.decPred _
  ∑ i : Fin m,
    EuclideanSpace.single i
      (if i ∈ problem.activeConstraintSet xStar then μ i else 0)

/-- Helper for Chapter12 Theorem 12.3.3: on an active coordinate, `activePart` returns the
original multiplier value. -/
private lemma activePart_apply_of_mem
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m))
    {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    activePart problem xStar μ i = μ i := by
  classical
  -- Evaluate the finite `single` expansion at the requested active coordinate.
  simp [activePart, hi]

/-- Helper for Chapter12 Theorem 12.3.3: on an inactive coordinate, `activePart` vanishes. -/
private lemma activePart_apply_of_not_mem
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m))
    {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    activePart problem xStar μ i = 0 := by
  classical
  -- Inactive coordinates contribute only zeros in the active-part expansion.
  simp [activePart, hi]

/-- Helper for Chapter12 Theorem 12.3.3: `activeCoordinates problem xStar μ` records the active
coordinates of `μ` on the active-constraint subtype. -/
private def activeCoordinates
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar} :=
  let _ : Fintype {i // i ∈ problem.activeConstraintSet xStar} := Fintype.ofFinite _
  WithLp.toLp 2 (fun j ↦ μ j.1)

/-- Helper for Chapter12 Theorem 12.3.3: the active-constraint subtype is finite because it is a
subtype of `Fin m`. -/
private noncomputable instance activeConstraintSetFintype
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    Fintype {i // i ∈ problem.activeConstraintSet xStar} :=
  Fintype.ofFinite _

/-- Helper for Chapter12 Theorem 12.3.3: `activeEmbedding problem xStar` inserts an active
coordinate vector into the full multiplier space and fills inactive coordinates with `0`. -/
private def activeEmbeddingFun
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →L[ℝ] (Fin m → ℝ) :=
  let L :
      ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    Fintype.linearCombination ℝ (fun j ↦ (Pi.single j.1 (1 : ℝ) : Fin m → ℝ))
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Helper for Chapter12 Theorem 12.3.3: `activeEmbedding problem xStar` inserts an active
coordinate vector into the full multiplier space and fills inactive coordinates with `0`. -/
private def activeEmbedding
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar} →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  let fromEuclidean :
      EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar} →L[ℝ]
        ({i // i ∈ problem.activeConstraintSet xStar} → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : {i // i ∈ problem.activeConstraintSet xStar} ↦ ℝ)).toContinuousLinearMap
  let toEuclidean :
      (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
  toEuclidean.comp ((activeEmbeddingFun problem xStar).comp fromEuclidean)

/-- Helper for Chapter12 Theorem 12.3.3: `activeEmbeddingFun problem xStar` evaluates to the
stored active coordinate at an active ambient index. -/
private lemma activeEmbeddingFun_apply_of_mem
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (u : {i // i ∈ problem.activeConstraintSet xStar} → ℝ)
    {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    activeEmbeddingFun problem xStar u i = u ⟨i, hi⟩ := by
  classical
  -- The ambient coordinate expansion collapses to the unique active subtype index above `i`.
  change
    ((Fintype.linearCombination ℝ
        (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          (Pi.single j.1 (1 : ℝ) : Fin m → ℝ))) u) i = u ⟨i, hi⟩
  rw [Fintype.linearCombination_apply]
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨i, hi⟩ (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    have hij : i ≠ (j : Fin m) := by
      intro hEq
      apply hj
      exact Subtype.ext hEq.symm
    simp [Pi.single_apply, hij]

/-- Helper for Chapter12 Theorem 12.3.3: `activeEmbeddingFun problem xStar` vanishes at an
inactive ambient index. -/
private lemma activeEmbeddingFun_apply_of_not_mem
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (u : {i // i ∈ problem.activeConstraintSet xStar} → ℝ)
    {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    activeEmbeddingFun problem xStar u i = 0 := by
  classical
  -- No active-subtype index lands on an inactive ambient coordinate, so every `single` term
  -- vanishes there.
  change
    ((Fintype.linearCombination ℝ
        (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          (Pi.single j.1 (1 : ℝ) : Fin m → ℝ))) u) i = 0
  rw [Fintype.linearCombination_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro j _
  have hij : i ≠ (j : Fin m) := by
    intro hEq
    apply hi
    simpa [hEq] using j.property
  simp [Pi.single_apply, hij]

/-- Helper for Chapter12 Theorem 12.3.3: on active coordinates, `activeEmbedding` returns the
stored active value. -/
private lemma activeEmbedding_apply_of_mem
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar})
    {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    activeEmbedding problem xStar u i = u ⟨i, hi⟩ := by
  -- Unpack the active Euclidean coordinates to the finite function space, insert them there,
  -- then repackage to the ambient Euclidean space.
  change activeEmbeddingFun problem xStar (WithLp.ofLp u) i = (WithLp.ofLp u) ⟨i, hi⟩
  simpa using activeEmbeddingFun_apply_of_mem problem xStar (WithLp.ofLp u) hi

/-- Helper for Chapter12 Theorem 12.3.3: on inactive coordinates, `activeEmbedding` vanishes. -/
private lemma activeEmbedding_apply_of_not_mem
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar})
    {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    activeEmbedding problem xStar u i = 0 := by
  -- Inactive ambient coordinates are exactly the zero coordinates of the inserted active
  -- function.
  change activeEmbeddingFun problem xStar (WithLp.ofLp u) i = 0
  simpa using activeEmbeddingFun_apply_of_not_mem problem xStar (WithLp.ofLp u) hi

/-- Helper for Chapter12 Theorem 12.3.3: embedding the active coordinates of `μ` recovers the
truncated multiplier `activePart problem xStar μ`. -/
private lemma activeEmbedding_activeCoordinates_eq_activePart
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    activeEmbedding problem xStar (activeCoordinates problem xStar μ) =
      activePart problem xStar μ := by
  classical
  ext i
  -- Compare active and inactive ambient coordinates separately.
  by_cases hi : i ∈ problem.activeConstraintSet xStar
  · rw [activeEmbedding_apply_of_mem problem xStar (activeCoordinates problem xStar μ) hi]
    rw [activePart_apply_of_mem problem xStar μ hi]
    change (WithLp.ofLp (activeCoordinates problem xStar μ)) ⟨i, hi⟩ = μ i
    simp [activeCoordinates]
  · rw [activeEmbedding_apply_of_not_mem problem xStar (activeCoordinates problem xStar μ) hi]
    rw [activePart_apply_of_not_mem problem xStar μ hi]

/-- Helper for Chapter12 Theorem 12.3.3: discarding inactive coordinates cannot increase the
multiplier norm. -/
private lemma norm_activeCoordinates_le
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    ‖activeCoordinates problem xStar μ‖ ≤ ‖μ‖ := by
  classical
  have hActiveSq :
      ‖activeCoordinates problem xStar μ‖ ^ (2 : ℕ) =
        ∑ j : {i // i ∈ problem.activeConstraintSet xStar}, (μ j.1) ^ (2 : ℕ) := by
    -- The active-coordinate Euclidean norm is the square-sum over the active subtype.
    simpa [activeCoordinates] using
      (EuclideanSpace.real_norm_sq_eq (activeCoordinates problem xStar μ))
  have hActiveLeFull :
      (∑ j : {i // i ∈ problem.activeConstraintSet xStar}, (μ j.1) ^ (2 : ℕ)) ≤
        ∑ i : Fin m, (μ i) ^ (2 : ℕ) := by
    have hReindex :
        (∑ j : {i // i ∈ problem.activeConstraintSet xStar}, (μ j.1) ^ (2 : ℕ)) =
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar)
            (fun i ↦ (μ i) ^ (2 : ℕ)) := by
      change
        Finset.sum Finset.univ (fun j : {i // i ∈ problem.activeConstraintSet xStar} ↦
          (μ j.1) ^ (2 : ℕ)) =
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar)
            (fun i ↦ (μ i) ^ (2 : ℕ))
      rw [← Finset.univ_map_subtype (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar)]
      rw [Finset.sum_map]
      rfl
    rw [hReindex]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _)
      (by
        intro i _ hiNot
        exact sq_nonneg (μ i))
  have hFullSq :
      ‖μ‖ ^ (2 : ℕ) = ∑ i : Fin m, (μ i) ^ (2 : ℕ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hSq : ‖activeCoordinates problem xStar μ‖ ^ (2 : ℕ) ≤ ‖μ‖ ^ (2 : ℕ) := by
    nlinarith [hActiveSq, hActiveLeFull, hFullSq]
  nlinarith [hSq, norm_nonneg (activeCoordinates problem xStar μ), norm_nonneg μ]

/-- Helper for Chapter12 Theorem 12.3.3: `problem.activeConstraintJacobian x xStar` depends only
on the active coordinates of the multiplier argument. -/
private lemma activeConstraintJacobian_apply_activePart
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    problem.activeConstraintJacobian x xStar (activePart problem xStar μ) =
      problem.activeConstraintJacobian x xStar μ := by
  classical
  -- The Jacobian sum already discards inactive multiplier coordinates.
  calc
    problem.activeConstraintJacobian x xStar (activePart problem xStar μ) =
        ∑ i : Fin m,
          if i ∈ problem.activeConstraintSet xStar then
            (activePart problem xStar μ i) •
              (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x)
          else
            0 := by
              simp [StandardPenaltyProblem.activeConstraintJacobian,
                ContinuousLinearMap.smulRight_apply]
    _ =
        ∑ i : Fin m,
          if i ∈ problem.activeConstraintSet xStar then
            μ i •
              (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x)
          else
            0 := by
              refine Finset.sum_congr rfl ?_
              intro i _
              by_cases hi : i ∈ problem.activeConstraintSet xStar
              · simp [hi, activePart_apply_of_mem problem xStar μ hi]
              · simp [hi]
    _ = problem.activeConstraintJacobian x xStar μ := by
          simp [StandardPenaltyProblem.activeConstraintJacobian,
            ContinuousLinearMap.smulRight_apply]

/-- Helper for Chapter12 Theorem 12.3.3: the scalar coefficient measuring the summed active
constraint-gradient perturbation between `x_k` and `xStar`. -/
private def activeConstraintGradientDifferenceSum
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) : ℕ → ℝ :=
  let _ : DecidablePred (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) :=
    Classical.decPred _
  fun k ↦
    ∑ i : Fin m,
      if i ∈ problem.activeConstraintSet xStar then
        ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) xStar -
            @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k)‖
      else
        0

/-- Helper for Chapter12 Theorem 12.3.3: the finite active-set sum of current-versus-limit
constraint-gradient norms tends to `0` along the SQP iterates. -/
private lemma activeConstraintGradientDifferenceSum_tendsto_zero
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    Tendsto
      (activeConstraintGradientDifferenceSum problem x h1231.xStar)
      atTop
      (nhds (0 : ℝ)) := by
  classical
  -- Each active constraint gradient converges to its limit value at `xStar`, and the active set
  -- is finite, so their norm sum also vanishes.
  have hSum :
      Tendsto
        (fun k : ℕ ↦
          ∑ i : Fin m,
            if i ∈ problem.activeConstraintSet h1231.xStar then
              ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                  h1231.xStar -
                  @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k)‖
            else
              0)
        atTop
        (nhds
          (∑ i : Fin m,
            if i ∈ problem.activeConstraintSet h1231.xStar then
              (0 : ℝ)
            else
              0)) := by
    refine tendsto_finsetSum
      (f := fun i : Fin m => fun k : ℕ =>
        if i ∈ problem.activeConstraintSet h1231.xStar then
          ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
              h1231.xStar -
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k)‖
        else
          0)
      (s := (Finset.univ : Finset (Fin m))) ?_
    intro i _
    by_cases hiActive : i ∈ problem.activeConstraintSet h1231.xStar
    · -- Continuity of the `i`-th gradient turns the coordinate difference norm into a
      -- scalar sequence converging to `0`.
      have hGrad :
          Tendsto
            (fun k ↦
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k))
            atTop
            (nhds
              (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                h1231.xStar)) :=
        (constraintGradient_continuousAt problem h1231 i).tendsto.comp h1231.tendsto_xSeq
      have hDiff :
          Tendsto
            (fun k ↦
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                  h1231.xStar -
                @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k))
            atTop
            (nhds (0 : EuclideanSpace ℝ (Fin n))) := by
        have hConst :
            Tendsto
              (fun _ : ℕ ↦
                @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                  h1231.xStar)
              atTop
              (nhds
                (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                  h1231.xStar)) :=
          tendsto_const_nhds
        simpa using hConst.sub hGrad
      simpa [hiActive] using hDiff.norm
    · simpa [hiActive] using tendsto_const_nhds
  simpa [activeConstraintGradientDifferenceSum] using hSum

/-- Helper for Chapter12 Theorem 12.3.3: the current active-Jacobian adjoint differs from the
limit active-Jacobian adjoint by at most the iterate norm times the summed active gradient
perturbation. -/
private lemma activeConstraintJacobianAdjoint_perturbation_le
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ‖(((problem.activeConstraintJacobian h1231.xStar h1231.xStar) -
            problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)‖ ≤
      activeConstraintGradientDifferenceSum problem x h1231.xStar k *
        ‖p‖ := by
  classical
  let diffVec :
      EuclideanSpace ℝ (Fin m) :=
    (((problem.activeConstraintJacobian h1231.xStar h1231.xStar) -
          problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)
  -- Expand the Euclidean multiplier vector coordinatewise and bound each coordinate by
  -- Cauchy-Schwarz against the gradient perturbation at that index.
  calc
    ‖diffVec‖ = ‖∑ i : Fin m, EuclideanSpace.single i (diffVec i)‖ := by
      congr 1
      ext i
      simp [diffVec]
    _ ≤ ∑ i : Fin m, ‖EuclideanSpace.single i (diffVec i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |diffVec i| := by
      simp
    _ ≤
        ∑ i : Fin m,
          (if i ∈ problem.activeConstraintSet h1231.xStar then
            ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                h1231.xStar -
                @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                  (x k)‖
          else
            0) *
            ‖p‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i ∈ problem.activeConstraintSet h1231.xStar
          · have hcoord :
                diffVec i =
                  dotProduct p
                    (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                        h1231.xStar -
                      @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                        (x k)) := by
              calc
                diffVec i =
                    (((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p) i) -
                      (((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p) i) := by
                        simp [diffVec]
                _ =
                    dotProduct p
                      (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _
                          (problem.constraint i) h1231.xStar) -
                      dotProduct p
                        (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _
                            (problem.constraint i) (x k)) := by
                          rw [problem.activeConstraintJacobian_adjoint_apply_of_mem_activeConstraintSet
                              h1231.xStar h1231.xStar p hi,
                            problem.activeConstraintJacobian_adjoint_apply_of_mem_activeConstraintSet
                              (x k) h1231.xStar p hi]
                _ =
                    dotProduct p
                      (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                          h1231.xStar -
                        @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                          (x k)) := by
                            rw [dotProduct_sub]
            simp [hcoord, hi]
            have hCauchy :
                |dotProduct p
                    (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                        h1231.xStar -
                      @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                        (x k))| ≤
                  ‖p‖ *
                    ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                        h1231.xStar -
                        @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                          (x k)‖ := by
              simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, sub_eq_add_neg,
                mul_comm] using
                abs_real_inner_le_norm
                  (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                      h1231.xStar -
                    @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i)
                      (x k))
                  p
            simpa [mul_comm] using hCauchy
          · have hcoord :
                diffVec i = 0 := by
              calc
                diffVec i =
                    (((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p) i) -
                      (((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p) i) := by
                        simp [diffVec]
                _ = 0 - 0 := by
                      rw [problem.activeConstraintJacobian_adjoint_apply_of_not_mem_activeConstraintSet
                            h1231.xStar h1231.xStar p hi,
                        problem.activeConstraintJacobian_adjoint_apply_of_not_mem_activeConstraintSet
                          (x k) h1231.xStar p hi]
                _ = 0 := by simp
            simp [hcoord, hi, norm_nonneg p]
    _ = activeConstraintGradientDifferenceSum problem x h1231.xStar k * ‖p‖ := by
            simp [activeConstraintGradientDifferenceSum, Finset.sum_mul]

/-- Helper for Chapter12 Theorem 12.3.3: the operator norm of the current-versus-limit active
Jacobian adjoint is controlled by the finite active-gradient perturbation sum. -/
private lemma activeConstraintJacobianAdjoint_opNorm_le_gradientDifferenceSum
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ) :
    ‖((problem.activeConstraintJacobian h1231.xStar h1231.xStar -
            problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)‖ ≤
      activeConstraintGradientDifferenceSum problem x h1231.xStar k := by
  -- Upgrade the pointwise perturbation estimate to an operator-norm bound so later proofs can
  -- treat the current active Jacobian as one bounded linear map.
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · dsimp [activeConstraintGradientDifferenceSum]
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> positivity
  · intro p
    simpa using activeConstraintJacobianAdjoint_perturbation_le problem x h1231 k p

/-- Helper for Chapter12 Theorem 12.3.3: replacing the fixed Jacobian `A(xStar)` by the current
Jacobian `A(x_k)` in the active-value Taylor remainder only changes the remainder by another
little-`o(‖x_k - xStar‖)` term. -/
private lemma activeConstraintValues_currentLinearization_isLittleO_iterateError
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    (fun k ↦
      ‖problem.activeConstraintValues (x k) h1231.xStar -
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k - h1231.xStar))‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖ := by
  classical
  let xErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - h1231.xStar
  let AStar :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian h1231.xStar h1231.xStar
  let gradDiffSum : ℕ → ℝ := activeConstraintGradientDifferenceSum problem x h1231.xStar
  have hFixed :
      (fun k ↦
        ‖problem.activeConstraintValues (x k) h1231.xStar -
            (AStar.adjoint (xErr k))‖) =o[atTop]
        fun k ↦ ‖xErr k‖ := by
    simpa [xErr, AStar] using
      activeConstraintValues_starLinearization_isLittleO_iterateError problem x h1231
  have hGradDiffSum :
      Tendsto gradDiffSum atTop (nhds (0 : ℝ)) := by
    simpa [gradDiffSum] using
      activeConstraintGradientDifferenceSum_tendsto_zero problem x h1231
  have hGradDiffLittle :
      gradDiffSum =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 hGradDiffSum
  have hProduct :
      (fun k ↦ gradDiffSum k * ‖xErr k‖) =o[atTop] fun k ↦ ‖xErr k‖ := by
    simpa [xErr] using
      hGradDiffLittle.mul_isBigO (Asymptotics.isBigO_refl (fun k ↦ ‖xErr k‖) atTop)
  have hPerturb :
      (fun k ↦
        ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)
            (xErr k))‖) =o[atTop]
        fun k ↦ ‖xErr k‖ := by
    -- The active-Jacobian perturbation is bounded by the small gradient-sum coefficient times
    -- the iterate error norm.
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [hProduct.bound hc] with k hk
    have hApplyBound :
        ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint) (xErr k))‖ ≤
          gradDiffSum k * ‖xErr k‖ := by
      simpa [AStar, xErr, gradDiffSum] using
        activeConstraintJacobianAdjoint_perturbation_le problem x h1231 k (xErr k)
    have hk' :
        gradDiffSum k * ‖xErr k‖ ≤ c * ‖xErr k‖ := by
      have hGradDiffSum_nonneg : 0 ≤ gradDiffSum k := by
        dsimp [gradDiffSum, activeConstraintGradientDifferenceSum]
        exact Finset.sum_nonneg fun i _ ↦ by
          split_ifs <;> positivity
      have hk'' :
          |gradDiffSum k| * ‖xErr k‖ ≤ c * ‖xErr k‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
      simpa [abs_of_nonneg hGradDiffSum_nonneg] using hk''
    simpa [xErr, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hApplyBound.trans hk'
  have hSum :
      (fun k ↦
        ‖problem.activeConstraintValues (x k) h1231.xStar -
            AStar.adjoint (xErr k)‖ +
          ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)
              (xErr k))‖) =o[atTop]
        fun k ↦ ‖xErr k‖ :=
    hFixed.add hPerturb
  -- Split the current linearization remainder into the fixed linearization remainder plus the
  -- current-versus-limit Jacobian perturbation.
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hSum.bound hc] with k hk
  have hsplit :
      problem.activeConstraintValues (x k) h1231.xStar -
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint (xErr k)) =
        (problem.activeConstraintValues (x k) h1231.xStar - AStar.adjoint (xErr k)) +
          (((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)
            (xErr k)) := by
    calc
      problem.activeConstraintValues (x k) h1231.xStar -
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint (xErr k)) =
        (problem.activeConstraintValues (x k) h1231.xStar - AStar.adjoint (xErr k)) +
          (AStar.adjoint (xErr k) -
            (problem.activeConstraintJacobian (x k) h1231.xStar).adjoint (xErr k)) := by
              abel
      _ =
        (problem.activeConstraintValues (x k) h1231.xStar - AStar.adjoint (xErr k)) +
          (((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)
            (xErr k)) := by
              simp
  have hBound :
      ‖problem.activeConstraintValues (x k) h1231.xStar -
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint (xErr k))‖ ≤
        ‖problem.activeConstraintValues (x k) h1231.xStar - AStar.adjoint (xErr k)‖ +
          ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)
              (xErr k))‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  have hk' :
      ‖problem.activeConstraintValues (x k) h1231.xStar - AStar.adjoint (xErr k)‖ +
          ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint)
              (xErr k))‖ ≤
        c * ‖xErr k‖ := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  simpa [xErr, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hBound.trans hk'

/-- Helper for Chapter12 Theorem 12.3.3: if the active Jacobian adjoint vanishes at `xStar`,
then the vector is orthogonal to every active constraint gradient in the source sense
`A(xStar)ᵀ p = 0`. -/
private lemma activeConstraintOrthogonal_of_activeConstraintJacobianAdjoint_eq_zero
    (problem : StandardPenaltyProblem n m)
    (xStar p : EuclideanSpace ℝ (Fin n))
    (hAdj :
      (problem.activeConstraintJacobian xStar xStar).adjoint p = 0) :
    problem.activeConstraintOrthogonal xStar p := by
  intro i hi
  have hcoord :
      ((problem.activeConstraintJacobian xStar xStar).adjoint p) i = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hAdj
  -- Read the vanishing adjoint coordinate as the matching active gradient pairing.
  have hdot :
      dotProduct p
        (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) xStar) = 0 := by
    calc
      dotProduct p
          (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) xStar) =
        ((problem.activeConstraintJacobian xStar xStar).adjoint p) i := by
          symm
          exact
            problem.activeConstraintJacobian_adjoint_apply_of_mem_activeConstraintSet
              xStar xStar p hi
      _ = 0 := hcoord
  -- Convert the coordinate pairing back to the source linearized-constraint owner.
  rw [linearizedConstraintPairing_eq_fderiv_constraint]
  rw [fderiv_constraint_eq_dotProduct_gradient]
  exact hdot

/-- Helper for Chapter12 Theorem 12.3.3: on the eventual SQP tail, the projected residual
`P_k (g_k + B_k d_k)` vanishes exactly because every feasible nullspace line is stationary at the
subproblem minimizer. -/
private lemma projectedResidual_eq_zero_eventually_of_sqpSolution
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d) :
    ∀ᶠ k in atTop,
      problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          (gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
            B k (d k)) = 0 := by
  have hSolEventually := hAssumption1232.eventually
  filter_upwards [hSolEventually, hBselfAdjoint] with k hSol hBk
  let residual :
      EuclideanSpace ℝ (Fin n) :=
    gradient problem.objective (x k) -
      problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
      B k (d k)
  let z :
      EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar residual
  have hzKer :
      (problem.activeConstraintJacobian (x k) h1231.xStar).adjoint z = 0 := by
    simpa [z] using
      problem.activeConstraintNullspaceProjection_mapsToKer
        (x := x k) (xStar := h1231.xStar) residual
  have hInnerZero : inner ℝ residual z = 0 := by
    -- The line-minimizer stationarity lemma applies exactly to the projected nullspace
    -- direction `z`.
    simpa [residual, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, z] using
      (nullspaceResidual_inner_eq_zero_of_sqpSolution
        (Point := EuclideanSpace ℝ (Fin n))
        (Multiplier := EuclideanSpace ℝ (Fin m))
        (g :=
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        (B := B k)
        (A := problem.activeConstraintJacobian (x k) h1231.xStar)
        (cHat := problem.activeConstraintValues (x k) h1231.xStar)
        (d := d k)
        (z := z)
        hBk
        hSol
        hzKer)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint.toLinearMap).ker
  have hzMem : z ∈ K := by
    simpa [K, LinearMap.mem_ker] using hzKer
  have hProj :
      inner ℝ z residual = inner ℝ z z := by
    -- Compare `residual` with its orthogonal projection onto the kernel using that `z` already
    -- lies in the kernel.
    calc
      inner ℝ z residual = inner ℝ (K.starProjection z) residual := by
        rw [Submodule.starProjection_eq_self_iff.mpr hzMem]
      _ = inner ℝ z (K.starProjection residual) :=
        K.inner_starProjection_left_eq_right z residual
      _ = inner ℝ z z := by
        simp [K, z, StandardPenaltyProblem.activeConstraintNullspaceProjection]
  have hSelfZero : inner ℝ z z = 0 := by
    rw [← hProj]
    simpa [real_inner_comm] using hInnerZero
  -- Vanishing norm in the kernel forces the projected residual itself to be zero.
  exact inner_self_eq_zero.mp hSelfZero

/-- Helper for Chapter12 Theorem 12.3.3: the limit stacked operator
`p ↦ (PStar (WStar p), AStarᵀ p)` has trivial kernel, which is exactly the source full-column-rank
argument `(12.3.20)–(12.3.22)`. -/
private lemma activeWStarConstraintPairAt_injective
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    Function.Injective
      (fun p : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2
          ( (problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar)
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p)
          , ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p) )) := by
  let AStar :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian h1231.xStar h1231.xStar
  let PStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar
  let WStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.lagrangianHessianAt h1231.xStar h1231.lamStar
  let projectedHessian : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    PStar.comp WStar
  intro p q hEq
  have hProjectedEq : projectedHessian p = projectedHessian q := by
    simpa [projectedHessian, PStar, WStar] using
      congrArg
        (fun z : WithLp 2
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ z.fst)
        hEq
  have hAdjointEq : AStar.adjoint p = AStar.adjoint q := by
    simpa [AStar] using
      congrArg
        (fun z : WithLp 2
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ z.snd)
        hEq
  have hProjectedZero : projectedHessian (p - q) = 0 := by
    -- The upper coordinate of the packed pair vanishes on the kernel difference.
    calc
      projectedHessian (p - q) = projectedHessian p - projectedHessian q := by
        simp [projectedHessian]
      _ = 0 := by rw [hProjectedEq, sub_self]
  have hAdjointZero : AStar.adjoint (p - q) = 0 := by
    -- The lower coordinate gives the exact active-nullspace condition for `p - q`.
    calc
      AStar.adjoint (p - q) = AStar.adjoint p - AStar.adjoint q := by
        simp [AStar]
      _ = 0 := by rw [hAdjointEq, sub_self]
  have hOrth :
      problem.activeConstraintOrthogonal h1231.xStar (p - q) :=
    activeConstraintOrthogonal_of_activeConstraintJacobianAdjoint_eq_zero
      problem h1231.xStar (p - q) (by simpa [AStar] using hAdjointZero)
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := AStar.adjoint.toLinearMap.ker
  have hDiffMem : p - q ∈ K := by
    simpa [K, LinearMap.mem_ker] using hAdjointZero
  have hInnerProj :
      inner ℝ (p - q) (WStar (p - q)) =
        inner ℝ (p - q) (PStar (WStar (p - q))) := by
    -- Because `p - q` already lies in `ker AStarᵀ`, projecting the Hessian image onto that
    -- kernel does not change its pairing with `p - q`.
    calc
      inner ℝ (p - q) (WStar (p - q)) = inner ℝ (K.starProjection (p - q)) (WStar (p - q)) := by
        rw [Submodule.starProjection_eq_self_iff.mpr hDiffMem]
      _ = inner ℝ (p - q) (K.starProjection (WStar (p - q))) :=
        K.inner_starProjection_left_eq_right (p - q) (WStar (p - q))
      _ = inner ℝ (p - q) (PStar (WStar (p - q))) := by
        rfl
  have hInnerZero : inner ℝ (p - q) (WStar (p - q)) = 0 := by
    have hProjTermZero : PStar (WStar (p - q)) = 0 := by
      simpa [projectedHessian, PStar, WStar] using hProjectedZero
    rw [hInnerProj, hProjTermZero]
    simp [projectedHessian, PStar, WStar]
  have hQuadraticZero :
      problem.lagrangianHessianQuadratic h1231.xStar h1231.lamStar (p - q) = 0 := by
    -- Rewrite the quadratic owner to the Euclidean inner product and then collapse the projected
    -- Hessian coordinate.
    rw [problem.lagrangianHessianQuadratic_eq_dotProduct_lagrangianHessianAt]
    calc
      dotProduct (p - q) (WStar (p - q)) = inner ℝ (p - q) (WStar (p - q)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct_comm]
      _ = 0 := hInnerZero
  have hDiffZero : p - q = 0 := by
    by_contra hNe
    exact
      (h1231.lagrangianHessianQuadratic_nondegenerate (p - q) hNe hOrth) hQuadraticZero
  exact sub_eq_zero.mp hDiffZero

/-- Helper for Chapter12 Theorem 12.3.3: the `L²` norm of a stacked pair is controlled by the
sum of its two coordinate norms. -/
private lemma withLpPair_norm_le
    {Point Multiplier : Type*}
    [NormedAddCommGroup Point] [NormedAddCommGroup Multiplier]
    (u : Point) (v : Multiplier) :
    ‖WithLp.toLp 2 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  -- Split the stacked pair into the pure first-coordinate and pure second-coordinate pieces.
  calc
    ‖WithLp.toLp 2 (u, v)‖ =
        ‖WithLp.toLp 2 (u, (0 : Multiplier)) + WithLp.toLp 2 ((0 : Point), v)‖ := by
          rw [← WithLp.toLp_add]
          simp
    _ ≤ ‖WithLp.toLp 2 (u, (0 : Multiplier))‖ +
          ‖WithLp.toLp 2 ((0 : Point), v)‖ := by
            exact norm_add_le _ _
    _ = ‖u‖ + ‖v‖ := by
          rw [WithLp.norm_toLp_fst 2 Point Multiplier, WithLp.norm_toLp_snd 2 Point Multiplier]

/-- Helper for Chapter12 Theorem 12.3.3: the second coordinate of `(12.3.18)` is the current
active-value Taylor remainder once the SQP feasibility equation is substituted. -/
private lemma currentActiveConstraintPairSecondCoordinate_isLittleO
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d) :
    (fun k ↦
      ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
          (x k + d k - h1231.xStar)) - 0‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖ := by
  let xErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - h1231.xStar
  have hCurrentLinearization :
      (fun k ↦
        ‖problem.activeConstraintValues (x k) h1231.xStar -
            ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
              (xErr k))‖) =o[atTop]
        fun k ↦ ‖xErr k‖ := by
    -- This is the second coordinate of `(12.3.18)` before using `A_kᵀ d_k = -ĉ(x_k)`.
    simpa [xErr] using
      activeConstraintValues_currentLinearization_isLittleO_iterateError problem x h1231
  have hSolEventually := hAssumption1232.eventually
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hCurrentLinearization.bound hc, hSolEventually] with k hk hSol
  have hRewrite :
      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
          (x k + d k - h1231.xStar)) - 0 =
        -(
          problem.activeConstraintValues (x k) h1231.xStar -
            ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
              (xErr k))) := by
    -- Route correction: substitute the SQP feasibility equation before exposing the Taylor
    -- remainder; this avoids another current-vs-limit Jacobian detour.
    calc
      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k + d k - h1231.xStar)) - 0 =
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            ((x k - h1231.xStar) + d k)) := by
              simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ =
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (xErr k)) +
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (d k)) := by
              simp [xErr]
      _ =
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (xErr k)) -
            problem.activeConstraintValues (x k) h1231.xStar := by
              rw [hSol.feasible]
              simp [sub_eq_add_neg]
      _ =
          -(
            problem.activeConstraintValues (x k) h1231.xStar -
              ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
                (xErr k))) := by
                  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hk' :
      ‖problem.activeConstraintValues (x k) h1231.xStar -
            ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
              (xErr k))‖ ≤
        c * ‖xErr k‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  have hBound :
      ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k + d k - h1231.xStar)) - 0‖ ≤
        c * ‖xErr k‖ := by
    calc
      ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k + d k - h1231.xStar)) - 0‖ =
          ‖problem.activeConstraintValues (x k) h1231.xStar -
              ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
                (xErr k))‖ := by
                  rw [hRewrite, norm_neg]
      _ ≤ c * ‖xErr k‖ := hk'
  simpa [xErr] using hBound

/-- Helper for Chapter12 Theorem 12.3.3: the first coordinate of `(12.3.18)` is the projected
fixed-`λ*` Lagrangian Taylor remainder, so its norm is little-`o(‖x_k - xStar‖)`. -/
private lemma currentActiveConstraintPairFirstCoordinate_isLittleO
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d) :
    (fun k ↦
      ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
            (x k + d k - h1231.xStar)) -
        (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))))‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖ := by
  let xErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - h1231.xStar
  let WStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.lagrangianHessianAt h1231.xStar h1231.lamStar
  have hProjectedZero :=
    projectedResidual_eq_zero_eventually_of_sqpSolution
      problem x d B h1231 hBselfAdjoint hAssumption1232
  have hTaylor :
      (fun k ↦
        ‖gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar -
            WStar (xErr k)‖) =o[atTop]
        fun k ↦ ‖xErr k‖ := by
    simpa [xErr, WStar] using lagrangianResidual_isLittleO_iterateError problem x h1231
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hTaylor.bound hc, hProjectedZero] with k hk hProjZero
  let residual :
      EuclideanSpace ℝ (Fin n) :=
    gradient problem.objective (x k) -
      problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar -
      WStar (xErr k)
  let Pk :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint.toLinearMap).ker
  have hk' : ‖residual‖ ≤ c * ‖xErr k‖ := by
    simpa [residual, xErr, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  have hArgFirst :
      WStar (x k + d k - h1231.xStar) = WStar (xErr k) + WStar (d k) := by
    -- Expand the iterate/step error before combining it with the projected model term.
    simp [xErr, WStar, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
      ContinuousLinearMap.map_add]
  have hArgModel :
      (B k - WStar) (d k) = B k (d k) - WStar (d k) := by
    simp [WStar]
  have hArgResidual :
      WStar (xErr k) - (gradient problem.objective (x k) -
          problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar) = -residual := by
    -- Rewrite the normalized first coordinate as the negative Taylor residual term.
    dsimp [residual]
    abel
  have hRewrite :
      Pk (WStar (x k + d k - h1231.xStar)) - (-(Pk ((B k - WStar) (d k)))) =
        -(Pk residual) := by
    -- Route correction: normalize the first coordinate to the projected Taylor residual before
    -- invoking the source stationarity identity `P_k (g_k + B_k d_k) = 0`.
    calc
      Pk (WStar (x k + d k - h1231.xStar)) - (-(Pk ((B k - WStar) (d k)))) =
          Pk (WStar (xErr k) + B k (d k)) := by
            rw [hArgFirst, hArgModel]
            simp [Pk, sub_eq_add_neg, add_assoc, add_left_comm, add_comm,
              ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub]
      _ =
          Pk (WStar (xErr k) + B k (d k)) -
            Pk (gradient problem.objective (x k) -
              problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
              B k (d k)) := by
                rw [hProjZero]
                simp
      _ =
          Pk
            ((WStar (xErr k) + B k (d k)) -
              (gradient problem.objective (x k) -
                problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar +
                B k (d k))) := by
                  rw [← ContinuousLinearMap.map_sub]
      _ =
          Pk (WStar (xErr k) -
            (gradient problem.objective (x k) -
              problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)) := by
                congr 1
                abel
      _ = Pk (-residual) := by
            rw [hArgResidual]
      _ = -(Pk residual) := by
            rw [ContinuousLinearMap.map_neg]
  have hProjectionContraction :
      ‖Pk residual‖ ≤ ‖residual‖ := by
    -- Rewrite the Chapter 12 owner to the ambient kernel projection and apply the canonical
    -- contraction estimate for orthogonal projections.
    calc
      ‖Pk residual‖ =
          ‖K.starProjection residual‖ := by
            have hPk :
                Pk = K.starProjection := by
              simpa [Pk, K] using
                (StandardPenaltyProblem.activeConstraintNullspaceProjection_eq_starProjection
                  (problem := problem)
                  (x := x k)
                  (xStar := h1231.xStar))
            rw [hPk]
      _ ≤ ‖residual‖ := K.norm_starProjection_apply_le residual
  have hBound :
      ‖Pk (WStar (x k + d k - h1231.xStar)) - (-(Pk ((B k - WStar) (d k))))‖ ≤
        c * ‖xErr k‖ := by
    calc
      ‖Pk (WStar (x k + d k - h1231.xStar)) - (-(Pk ((B k - WStar) (d k))))‖ =
          ‖Pk residual‖ := by
            rw [hRewrite, norm_neg]
      _ ≤ ‖residual‖ := hProjectionContraction
      _ ≤ c * ‖xErr k‖ := hk'
  simpa [Pk, xErr, WStar] using hBound

/-- Helper for Chapter12 Theorem 12.3.3: the source matrix identity `(12.3.18)` becomes a single
stacked `WithLp` little-`o` estimate for the current pair
`(P_k (WStar p_k), A(x_k)ᵀ p_k)`. -/
private lemma stackedCurrentPair_stepError_isLittleO
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d) :
    (fun k ↦
      ‖WithLp.toLp 2
          ( (problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
                (x k + d k - h1231.xStar)) -
              (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
                ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))))
          , ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
                (x k + d k - h1231.xStar)) - 0 )‖) =o[atTop]
      fun k ↦ ‖x k - h1231.xStar‖ := by
  let xErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - h1231.xStar
  have hFirstCoordinate :=
    currentActiveConstraintPairFirstCoordinate_isLittleO
      problem x d B h1231 hBselfAdjoint hAssumption1232
  have hSecondCoordinate :=
    currentActiveConstraintPairSecondCoordinate_isLittleO
      problem x d B h1231 hAssumption1232
  have hCoordinateSum :
      (fun k ↦
        ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k + d k - h1231.xStar)) -
          (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))))‖ +
          ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
              (x k + d k - h1231.xStar)) - 0‖) =o[atTop]
        fun k ↦ ‖x k - h1231.xStar‖ :=
    hFirstCoordinate.add hSecondCoordinate
  -- Package the two coordinate estimates only after both coordinates have been normalized
  -- separately; this keeps the `WithLp` step as a single norm comparison.
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hCoordinateSum.bound hc] with k hk
  have hk' :
      ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k + d k - h1231.xStar)) -
          (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))))‖ +
        ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k + d k - h1231.xStar)) - 0‖ ≤
        c * ‖xErr k‖ := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _))] using hk
  have hPacked :
      ‖WithLp.toLp 2
          ( (problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
                (x k + d k - h1231.xStar)) -
              (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
                ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))))
          , ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
                (x k + d k - h1231.xStar)) - 0 )‖ ≤
        ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k + d k - h1231.xStar)) -
          (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))))‖ +
          ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
              (x k + d k - h1231.xStar)) - 0‖ := by
    exact withLpPair_norm_le _ _
  simpa [xErr] using hPacked.trans hk'

/-- Helper for Chapter12 Theorem 12.3.3: injectivity of the frozen stacked operator
`p ↦ (PStar (WStar p), A(xStar)ᵀ p)` yields a quantitative lower norm bound on the same pair in
the canonical `L²` product norm. -/
private lemma activeWStarConstraintPairAt_uniformLowerBound
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ γ : ℝ,
      0 < γ ∧
        ∀ p : EuclideanSpace ℝ (Fin n),
          γ * ‖p‖ ≤
            ‖WithLp.toLp 2
                (((problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar)
                    (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
                  ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p)))‖ := by
  let AStar :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian h1231.xStar h1231.xStar
  let PStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar
  let WStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.lagrangianHessianAt h1231.xStar h1231.lamStar
  let T :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    ((PStar.comp WStar).toLinearMap).prod AStar.adjoint
  have hT_injective : Function.Injective T := by
    intro p q hpq
    have hStack :
        WithLp.toLp 2
          (((problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar)
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
            (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p)) =
        WithLp.toLp 2
          (((problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar)
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar q),
            (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint q)) := by
      simpa [T, AStar, PStar, WStar] using hpq
    exact activeWStarConstraintPairAt_injective problem x h1231 hStack
  obtain ⟨K, hK_pos, hAnti⟩ :=
    (LinearMap.injective_iff_antilipschitz T).mp hT_injective
  let γ : ℝ := ((K : ℝ)⁻¹)
  have hγ_pos : 0 < γ := by
    -- The anti-Lipschitz injectivity constant becomes the desired lower singular-value bound.
    dsimp [γ]
    positivity
  have hLowerProd : ∀ p : EuclideanSpace ℝ (Fin n), γ * ‖p‖ ≤ ‖T p‖ := by
    intro p
    have hAntiNorm : ‖p‖ ≤ (K : ℝ) * ‖T p‖ := by
      simpa [dist_eq_norm, map_zero, T] using hAnti.le_mul_dist p 0
    have hScaled :
        (K : ℝ)⁻¹ * ‖p‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T p‖) := by
      exact mul_le_mul_of_nonneg_left hAntiNorm (by positivity)
    have hDiv :
        (K : ℝ)⁻¹ * ‖p‖ ≤ ‖T p‖ := by
      calc
        (K : ℝ)⁻¹ * ‖p‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T p‖) := hScaled
        _ = ‖T p‖ := by
          have hK_real_pos : 0 < (K : ℝ) := by positivity
          field_simp [hK_real_pos.ne', mul_assoc]
    simpa [γ, mul_comm, mul_left_comm, mul_assoc] using hDiv
  refine ⟨γ, hγ_pos, ?_⟩
  intro p
  let pair : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2
      (((problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar)
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
        (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p))
  have hStackNorm : ‖T p‖ ≤ ‖pair‖ := by
    -- The product norm of `T p` is bounded by the ambient `L²` product norm coordinatewise.
    rw [Prod.norm_def]
    refine max_le_iff.mpr ?_
    constructor
    · have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
      simpa [pair, T, AStar, PStar, WStar] using hFst
    · have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
      simpa [pair, T, AStar, PStar, WStar] using hSnd
  calc
    γ * ‖p‖ ≤ ‖T p‖ := hLowerProd p
    _ ≤ ‖pair‖ := hStackNorm
    _ =
        ‖WithLp.toLp 2
            (((problem.activeConstraintNullspaceProjection h1231.xStar h1231.xStar)
                (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
              (problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint p))‖ := rfl

/-- Helper for Chapter12 Theorem 12.3.3: a sufficiently small operator-norm perturbation
preserves half of an existing uniform lower bound. -/
private lemma smallOperatorPerturbationPreservesUniformLowerBoundLocal
    {Point F : Type*}
    [NormedAddCommGroup Point] [NormedAddCommGroup F]
    [NormedSpace ℝ Point] [NormedSpace ℝ F]
    (S T : Point →L[ℝ] F)
    {γ0 : ℝ}
    (hγ0_pos : 0 < γ0)
    (hT : ∀ y : Point, γ0 * ‖y‖ ≤ ‖T y‖)
    (hclose : ‖S - T‖ ≤ γ0 / 2) :
    ∀ y : Point, (γ0 / 2) * ‖y‖ ≤ ‖S y‖ := by
  intro y
  have hPert :
      ‖(S - T) y‖ ≤ (γ0 / 2) * ‖y‖ := by
    -- Control the pointwise perturbation by the operator norm before absorbing it into the
    -- frozen lower bound.
    calc
      ‖(S - T) y‖ ≤ ‖S - T‖ * ‖y‖ := (S - T).le_opNorm y
      _ ≤ (γ0 / 2) * ‖y‖ := by
        gcongr
  have hTriangle :
      ‖T y‖ ≤ ‖S y‖ + ‖(S - T) y‖ := by
    -- Rewrite `T y` through `S y - (S - T) y` so the triangle inequality exposes the desired
    -- lower bound on `‖S y‖`.
    calc
      ‖T y‖ = ‖S y - (S - T) y‖ := by
        simp
      _ ≤ ‖S y‖ + ‖(S - T) y‖ := norm_sub_le _ _
  nlinarith [hT y, hPert, hTriangle, hγ0_pos]

/-- Helper for Chapter12 Theorem 12.3.3: `activeRestrictedJacobian problem x xStar` restricts
the active Jacobian to the active-coordinate subtype at `xStar`. -/
private def activeRestrictedJacobian
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar} →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (problem.activeConstraintJacobian x xStar).comp (activeEmbedding problem xStar)

/-- Helper for Chapter12 Theorem 12.3.3: applying the active Jacobian to the ambient basis vector
at an active index returns the matching active constraint gradient. -/
private lemma activeConstraintJacobian_apply_single_of_mem
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n))
    (j : {i // i ∈ problem.activeConstraintSet xStar}) :
    problem.activeConstraintJacobian x xStar (EuclideanSpace.single j.1 (1 : ℝ)) =
      @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) x := by
  classical
  -- Evaluate the ambient active Jacobian on the active basis vector to isolate the active
  -- gradient carried by the `j`-th coordinate.
  ext row
  simp [StandardPenaltyProblem.activeConstraintJacobian, ContinuousLinearMap.smulRight_apply,
    j.property]
  rw [Finset.sum_eq_single j.1]
  · simp [j.property]
  · intro i _ hij
    simp [hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j.1))

/-- Helper for Chapter12 Theorem 12.3.3: the restricted Jacobian is the active-coordinate linear
combination of the active gradients at the base point. -/
private lemma activeRestrictedJacobian_apply_eq_sum
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet xStar}) :
    activeRestrictedJacobian problem x xStar u =
      ∑ j : {i // i ∈ problem.activeConstraintSet xStar},
        u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) x := by
  classical
  -- Expand the active embedding and then distribute the active Jacobian across the finite active
  -- linear combination.
  calc
    activeRestrictedJacobian problem x xStar u =
        (problem.activeConstraintJacobian x xStar) (activeEmbedding problem xStar u) := rfl
    _ =
        (problem.activeConstraintJacobian x xStar)
          (∑ j : {i // i ∈ problem.activeConstraintSet xStar},
            u j • EuclideanSpace.single j.1 (1 : ℝ)) := by
              congr 1
              ext i
              by_cases hi : i ∈ problem.activeConstraintSet xStar
              · rw [activeEmbedding_apply_of_mem problem xStar u hi]
                symm
                simpa [activeEmbeddingFun, Fintype.linearCombination_apply] using
                  (activeEmbeddingFun_apply_of_mem problem xStar (WithLp.ofLp u) hi)
              · rw [activeEmbedding_apply_of_not_mem problem xStar u hi]
                symm
                simpa [activeEmbeddingFun, Fintype.linearCombination_apply] using
                  (activeEmbeddingFun_apply_of_not_mem problem xStar (WithLp.ofLp u) hi)
    _ =
        ∑ j : {i // i ∈ problem.activeConstraintSet xStar},
          u j •
            (problem.activeConstraintJacobian x xStar)
              (EuclideanSpace.single j.1 (1 : ℝ)) := by
                simp
    _ =
        ∑ j : {i // i ∈ problem.activeConstraintSet xStar},
          u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) x := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [activeConstraintJacobian_apply_single_of_mem problem x xStar j]

/-- Helper for Chapter12 Theorem 12.3.3: LICQ on the active gradients at `xStar` gives a uniform
lower bound on the active-coordinate restricted Jacobian. -/
private lemma activeRestrictedJacobianAt_uniformLowerBound
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ γ0 : ℝ,
      0 < γ0 ∧
        ∀ u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet h1231.xStar},
          γ0 * ‖u‖ ≤
            ‖activeRestrictedJacobian problem h1231.xStar h1231.xStar u‖ := by
  classical
  let J := {i // i ∈ problem.activeConstraintSet h1231.xStar}
  let activeGrad : J → EuclideanSpace ℝ (Fin n) :=
    fun j ↦
      @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) h1231.xStar
  have hActiveGrad :
      LinearIndependent ℝ activeGrad := by
    -- The stored LICQ field is exactly linear independence of the active gradients on the active
    -- subtype once `LinearIndepOn` is unfolded.
    simpa [LinearIndepOn, activeGrad] using h1231.activeConstraint_linearIndependent
  let coordEquiv : EuclideanSpace ℝ J ≃L[ℝ] (J → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)
  let T : EuclideanSpace ℝ J →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (activeRestrictedJacobian problem h1231.xStar h1231.xStar).toLinearMap
  have hT_eq : T = (Fintype.linearCombination ℝ activeGrad).comp coordEquiv.toLinearMap := by
    -- The restricted Jacobian is exactly the finite active-coordinate linear combination map.
    ext u i
    simpa [T, activeGrad, coordEquiv, Fintype.linearCombination_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
        (activeRestrictedJacobian_apply_eq_sum problem h1231.xStar h1231.xStar u)
  have hT_injective : Function.Injective T := by
    have hFintype_injective : Function.Injective (Fintype.linearCombination ℝ activeGrad) := by
      intro u v huv
      have hFinsuppEq :
          Finsupp.linearCombination ℝ activeGrad
              ((Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm u) =
            Finsupp.linearCombination ℝ activeGrad
              ((Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm v) := by
        -- Convert the finitely indexed linear combination to the `Finsupp` API where linear
        -- independence gives injectivity directly.
        simpa [Finsupp.linearCombination_eq_fintype_linearCombination_apply] using huv
      have hCoeffEq :
          (Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm u =
            (Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm v :=
        hActiveGrad.finsuppLinearCombination_injective hFinsuppEq
      exact (Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm.injective hCoeffEq
    intro u v huv
    rw [hT_eq] at huv
    exact coordEquiv.injective (hFintype_injective huv)
  obtain ⟨K, hK_pos, hAnti⟩ :=
    (LinearMap.injective_iff_antilipschitz T).mp hT_injective
  let γ0 : ℝ := (K : ℝ)⁻¹
  have hγ0_pos : 0 < γ0 := by
    -- Convert the anti-Lipschitz constant into the reciprocal lower singular-value bound.
    dsimp [γ0]
    positivity
  have hLower : ∀ u : EuclideanSpace ℝ J, γ0 * ‖u‖ ≤ ‖T u‖ := by
    intro u
    have hAntiNorm : ‖u‖ ≤ (K : ℝ) * ‖T u‖ := by
      simpa [dist_eq_norm, map_zero, T] using hAnti.le_mul_dist u 0
    have hScaled :
        (K : ℝ)⁻¹ * ‖u‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T u‖) := by
      exact mul_le_mul_of_nonneg_left hAntiNorm (by positivity)
    have hDiv :
        (K : ℝ)⁻¹ * ‖u‖ ≤ ‖T u‖ := by
      calc
        (K : ℝ)⁻¹ * ‖u‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖T u‖) := hScaled
        _ = ‖T u‖ := by
            have hK_real_pos : 0 < (K : ℝ) := by positivity
            field_simp [hK_real_pos.ne', mul_assoc]
    simpa [γ0, mul_comm, mul_left_comm, mul_assoc] using hDiv
  refine ⟨γ0, hγ0_pos, ?_⟩
  intro u
  simpa [T] using hLower u

/-- Helper for Chapter12 Theorem 12.3.3: the current restricted Jacobian differs pointwise from
the frozen restricted Jacobian by at most the active-gradient perturbation sum times `‖u‖`. -/
private lemma activeRestrictedJacobian_perturbation_le
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ)
    (u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet h1231.xStar}) :
    ‖activeRestrictedJacobian problem (x k) h1231.xStar u -
        activeRestrictedJacobian problem h1231.xStar h1231.xStar u‖ ≤
      activeConstraintGradientDifferenceSum problem x h1231.xStar k * ‖u‖ := by
  classical
  let diffGrad :
      {i // i ∈ problem.activeConstraintSet h1231.xStar} → ℝ :=
    fun j ↦
      ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) h1231.xStar -
          @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k)‖
  have hCoeffEq :
      ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar}, diffGrad j =
        activeConstraintGradientDifferenceSum problem x h1231.xStar k := by
    -- Reindex the ambient active-set sum to the active subtype used by the restricted Jacobian.
    have hReindex :
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar}, diffGrad j =
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet h1231.xStar)
            (fun i ↦
            ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) h1231.xStar -
                @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k)‖) := by
      change
        Finset.sum Finset.univ (fun j : {i // i ∈ problem.activeConstraintSet h1231.xStar} ↦
          diffGrad j) =
          Finset.sum (Finset.univ.filter fun i : Fin m ↦ i ∈ problem.activeConstraintSet h1231.xStar)
            (fun i ↦
              ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) h1231.xStar -
                  @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k)‖)
      rw [← Finset.univ_map_subtype (fun i : Fin m ↦ i ∈ problem.activeConstraintSet h1231.xStar)]
      rw [Finset.sum_map]
      rfl
    rw [hReindex]
    simpa [activeConstraintGradientDifferenceSum] using
      (Finset.sum_filter (s := Finset.univ)
        (p := fun i : Fin m ↦ i ∈ problem.activeConstraintSet h1231.xStar)
        (f := fun i ↦
          ‖@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) h1231.xStar -
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) (x k)‖))
  have hRestrictedDifference :
      ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _
            (problem.constraint j.1) h1231.xStar =
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          u j •
            (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1)
                h1231.xStar) := by
    calc
      ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _
            (problem.constraint j.1) h1231.xStar =
          (∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
            u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k)) -
          ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
            u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _
              (problem.constraint j.1) h1231.xStar := by
            rfl
      _ =
          ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
            (u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
              u j • @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _
                (problem.constraint j.1) h1231.xStar) := by
            rw [Finset.sum_sub_distrib]
      _ =
          ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
            u j •
              (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
                @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1)
                  h1231.xStar) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [smul_sub]
  -- Expand both restricted Jacobians as active-coordinate sums and bound each summand by the
  -- corresponding active gradient perturbation.
  calc
    ‖activeRestrictedJacobian problem (x k) h1231.xStar u -
        activeRestrictedJacobian problem h1231.xStar h1231.xStar u‖ =
        ‖∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
            u j •
              (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
                @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1)
                  h1231.xStar)‖ := by
            rw [activeRestrictedJacobian_apply_eq_sum, activeRestrictedJacobian_apply_eq_sum]
            rw [hRestrictedDifference]
    _ ≤
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          ‖u j •
            (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1) (x k) -
              @gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint j.1)
                h1231.xStar)‖ := norm_sum_le _ _
    _ =
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          |u j| * diffGrad j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    _ ≤
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar},
          ‖u‖ * diffGrad j := by
            refine Finset.sum_le_sum ?_
            intro j _
            have huj : |u j| ≤ ‖u‖ := by
              simpa [Real.norm_eq_abs] using
                (PiLp.norm_apply_le (x := u) j)
            have hdiff_nonneg : 0 ≤ diffGrad j := norm_nonneg _
            nlinarith
    _ = ‖u‖ *
        ∑ j : {i // i ∈ problem.activeConstraintSet h1231.xStar}, diffGrad j := by
          rw [Finset.mul_sum]
    _ = activeConstraintGradientDifferenceSum problem x h1231.xStar k * ‖u‖ := by
          rw [hCoeffEq, mul_comm]

/-- Helper for Chapter12 Theorem 12.3.3: the operator norm of the current-versus-frozen
restricted Jacobian is controlled by the same active-gradient perturbation sum. -/
private lemma activeRestrictedJacobian_opNorm_le_gradientDifferenceSum
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ) :
    ‖activeRestrictedJacobian problem (x k) h1231.xStar -
        activeRestrictedJacobian problem h1231.xStar h1231.xStar‖ ≤
      activeConstraintGradientDifferenceSum problem x h1231.xStar k := by
  -- Upgrade the pointwise active-coordinate perturbation bound to an operator-norm bound.
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
  · dsimp [activeConstraintGradientDifferenceSum]
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs <;> positivity
  · intro u
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      activeRestrictedJacobian_perturbation_le problem x h1231 k u

/-- Helper for Chapter12 Theorem 12.3.3: after the active gradients have stabilized, the current
restricted Jacobian inherits half of the frozen LICQ lower bound. -/
private lemma eventually_activeRestrictedJacobian_uniformLowerBound
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ γ : ℝ,
      0 < γ ∧
        ∃ K : ℕ,
          ∀ {k : ℕ}, K ≤ k →
            ∀ u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet h1231.xStar},
              γ * ‖u‖ ≤ ‖activeRestrictedJacobian problem (x k) h1231.xStar u‖ := by
  obtain ⟨γ0, hγ0_pos, hFrozen⟩ :=
    activeRestrictedJacobianAt_uniformLowerBound problem x h1231
  have hSmallEventually :
      ∀ᶠ k in atTop,
        ‖activeRestrictedJacobian problem (x k) h1231.xStar -
            activeRestrictedJacobian problem h1231.xStar h1231.xStar‖ ≤ γ0 / 2 := by
    have hGradZero :
        Tendsto (activeConstraintGradientDifferenceSum problem x h1231.xStar) atTop (nhds 0) := by
      simpa using activeConstraintGradientDifferenceSum_tendsto_zero problem x h1231
    have hEventuallyLt :
        ∀ᶠ k in atTop, activeConstraintGradientDifferenceSum problem x h1231.xStar k < γ0 / 2 := by
      exact hGradZero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < γ0 / 2))
    filter_upwards [hEventuallyLt] with k hk
    have hOpNorm :
        ‖activeRestrictedJacobian problem (x k) h1231.xStar -
            activeRestrictedJacobian problem h1231.xStar h1231.xStar‖ ≤
          activeConstraintGradientDifferenceSum problem x h1231.xStar k :=
      activeRestrictedJacobian_opNorm_le_gradientDifferenceSum problem x h1231 k
    linarith
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hSmallEventually
  refine ⟨γ0 / 2, by positivity, K, ?_⟩
  intro k hk
  -- Absorb the small operator perturbation into the frozen active-coordinate coercivity bound.
  exact
    smallOperatorPerturbationPreservesUniformLowerBoundLocal
      (S := activeRestrictedJacobian problem (x k) h1231.xStar)
      (T := activeRestrictedJacobian problem h1231.xStar h1231.xStar)
      hγ0_pos
      hFrozen
      (hK k hk)

/-- Helper for Chapter12 Theorem 12.3.3: the adjoint of the active embedding is the active
coordinate projection on the multiplier space. -/
private lemma activeEmbedding_adjoint_eq_activeCoordinates
    (problem : StandardPenaltyProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin m)) :
    (activeEmbedding problem xStar).adjoint μ = activeCoordinates problem xStar μ := by
  classical
  ext j
  have hSingle :
      activeEmbedding problem xStar (EuclideanSpace.single j (1 : ℝ)) =
        EuclideanSpace.single j.1 (1 : ℝ) := by
    -- Compare ambient coordinates case-by-case to identify the active-basis vector image.
    ext i
    by_cases hi : i ∈ problem.activeConstraintSet xStar
    · by_cases hij : i = j.1
      · subst hij
        rw [activeEmbedding_apply_of_mem problem xStar (EuclideanSpace.single j (1 : ℝ))
          j.property]
        simp
      · rw [activeEmbedding_apply_of_mem problem xStar (EuclideanSpace.single j (1 : ℝ)) hi]
        have hij_sub : (⟨i, hi⟩ : {i // i ∈ problem.activeConstraintSet xStar}) ≠ j := by
          intro hEq
          exact hij (by simpa using congrArg Subtype.val hEq)
        simp [EuclideanSpace.single, hij, hij_sub]
    · rw [activeEmbedding_apply_of_not_mem problem xStar (EuclideanSpace.single j (1 : ℝ)) hi]
      have hij : i ≠ j.1 := by
        intro hEq
        exact hi (hEq ▸ j.property)
      simp [EuclideanSpace.single, hij]
  -- Test the adjoint against the active basis vector `EuclideanSpace.single j 1`.
  calc
    ((activeEmbedding problem xStar).adjoint μ) j =
        inner ℝ ((activeEmbedding problem xStar).adjoint μ)
          (EuclideanSpace.single j (1 : ℝ)) := by
          simpa using
            (EuclideanSpace.inner_single_right j (1 : ℝ)
              ((activeEmbedding problem xStar).adjoint μ)).symm
    _ =
        inner ℝ μ (activeEmbedding problem xStar (EuclideanSpace.single j (1 : ℝ))) := by
          simpa using
            (activeEmbedding problem xStar).adjoint_inner_left
              (EuclideanSpace.single j (1 : ℝ)) μ
    _ = inner ℝ μ (EuclideanSpace.single j.1 (1 : ℝ)) := by rw [hSingle]
    _ = μ j.1 := by
          simpa using (EuclideanSpace.inner_single_right j.1 (1 : ℝ) μ)
    _ = activeCoordinates problem xStar μ j := rfl

/-- Helper for Chapter12 Theorem 12.3.3: the adjoint of the restricted Jacobian is exactly the
active-coordinate truncation of the full current Jacobian adjoint. -/
private lemma activeRestrictedJacobian_adjoint_eq_activeCoordinates_currentAdjoint
    (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    (activeRestrictedJacobian problem x xStar).adjoint p =
      activeCoordinates problem xStar
        ((problem.activeConstraintJacobian x xStar).adjoint p) := by
  -- Rewrite the adjoint of the restricted Jacobian through the active embedding adjoint.
  calc
    (activeRestrictedJacobian problem x xStar).adjoint p =
        (activeEmbedding problem xStar).adjoint
          ((problem.activeConstraintJacobian x xStar).adjoint p) := by
            simp [activeRestrictedJacobian]
    _ =
        activeCoordinates problem xStar
          ((problem.activeConstraintJacobian x xStar).adjoint p) := by
            rw [activeEmbedding_adjoint_eq_activeCoordinates]

/-- Helper for Chapter12 Theorem 12.3.3: the orthogonal complement piece
`p - P_k p` is always realized by the current active Jacobian on some active-coordinate vector. -/
private lemma projectionComplement_eq_activeConstraintJacobian_apply
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ {i // i ∈ problem.activeConstraintSet h1231.xStar},
      p - problem.activeConstraintNullspaceProjection (x k) h1231.xStar p =
        activeRestrictedJacobian problem (x k) h1231.xStar u := by
  let Ak :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian (x k) h1231.xStar
  let Pk :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Ak.adjoint.toLinearMap.ker
  have hPk :
      Pk = K.starProjection := by
    -- Rewrite the Chapter 12 owner projection to the ambient orthogonal projection on the current
    -- kernel before using the canonical range/orthogonal decomposition.
    simpa [Pk, K] using
      (StandardPenaltyProblem.activeConstraintNullspaceProjection_eq_starProjection
        (problem := problem)
        (x := x k)
        (xStar := h1231.xStar))
  have hOrth :
      p - Pk p ∈ Kᗮ := by
    -- The projection complement is exactly the orthogonal part of `p` relative to the current
    -- kernel `ker (A(x_k)ᵀ)`.
    rw [hPk]
    exact Submodule.sub_starProjection_mem_orthogonal (K := K) p
  have hKerOrth :
      Kᗮ = Ak.toLinearMap.range := by
    -- For the current Jacobian, the orthogonal complement of `ker (A(x_k)ᵀ)` is exactly the
    -- Jacobian range.
    calc
      Kᗮ = (Ak.adjoint.toLinearMap).adjoint.range := by
        simpa [K] using (LinearMap.orthogonal_ker (A := Ak.adjoint.toLinearMap))
      _ = ((Ak.adjoint).adjoint).toLinearMap.range := by rfl
      _ = Ak.toLinearMap.range := by rw [ContinuousLinearMap.adjoint_adjoint]
  have hRange :
      p - Pk p ∈ Ak.toLinearMap.range := by
    -- In finite dimensions, the orthogonal complement of `ker (A(x_k)ᵀ)` is the range of the
    -- current Jacobian itself.
    rwa [← hKerOrth]
  rcases LinearMap.mem_range.mp hRange with ⟨μ, hμ⟩
  refine ⟨activeCoordinates problem h1231.xStar μ, ?_⟩
  -- Replace the ambient multiplier witness by its active coordinates; the Jacobian already
  -- discards all inactive entries.
  calc
    p - Pk p = Ak μ := hμ.symm
    _ = Ak (activePart problem h1231.xStar μ) := by
      symm
      exact activeConstraintJacobian_apply_activePart problem (x k) h1231.xStar μ
    _ =
        Ak (activeEmbedding problem h1231.xStar
          (activeCoordinates problem h1231.xStar μ)) := by
            rw [activeEmbedding_activeCoordinates_eq_activePart]
    _ = activeRestrictedJacobian problem (x k) h1231.xStar
          (activeCoordinates problem h1231.xStar μ) := by
            rfl

/-- Helper for Chapter12 Theorem 12.3.3: once the active restricted Jacobian is uniformly
coercive, the orthogonal complement `p - P_k p` is controlled by the current adjoint
`A(x_k)ᵀ p`. -/
private lemma eventually_projectionComplement_le_currentAdjoint
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ γ : ℝ,
      0 < γ ∧
        ∃ K : ℕ,
          ∀ {k : ℕ}, K ≤ k →
            ∀ p : EuclideanSpace ℝ (Fin n),
              γ * ‖p - problem.activeConstraintNullspaceProjection (x k) h1231.xStar p‖ ≤
                ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)‖ := by
  obtain ⟨γ, hγ_pos, K, hK⟩ :=
    eventually_activeRestrictedJacobian_uniformLowerBound problem x h1231
  refine ⟨γ, hγ_pos, K, ?_⟩
  intro k hk p
  let Pk :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
  let Ak :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian (x k) h1231.xStar
  let w : EuclideanSpace ℝ (Fin n) := p - Pk p
  rcases projectionComplement_eq_activeConstraintJacobian_apply problem x h1231 k p with
    ⟨u, hu⟩
  have huw : activeRestrictedJacobian problem (x k) h1231.xStar u = w := by
    simpa [w, Pk] using hu.symm
  have hLowerU : γ * ‖u‖ ≤ ‖w‖ := by
    simpa [huw] using hK hk u
  have hAdjointProjection :
      Ak.adjoint w = Ak.adjoint p := by
    -- The nullspace projection kills the active Jacobian adjoint, so only the orthogonal
    -- complement contributes to the current adjoint.
    calc
      Ak.adjoint w = Ak.adjoint (p - Pk p) := by rfl
      _ = Ak.adjoint p - Ak.adjoint (Pk p) := by simp [Ak, w]
      _ = Ak.adjoint p - 0 := by
            rw [StandardPenaltyProblem.activeConstraintNullspaceProjection_mapsToKer
              (problem := problem) (x := x k) (xStar := h1231.xStar) (p := p)]
      _ = Ak.adjoint p := by simp
  have hAdjointCoord :
      (activeRestrictedJacobian problem (x k) h1231.xStar).adjoint w =
        activeCoordinates problem h1231.xStar (Ak.adjoint p) := by
    rw [activeRestrictedJacobian_adjoint_eq_activeCoordinates_currentAdjoint]
    rw [hAdjointProjection]
  have hSquare :
      ‖w‖ ^ (2 : ℕ) ≤ ‖u‖ * ‖Ak.adjoint p‖ := by
    have hInner :
        inner ℝ ((activeRestrictedJacobian problem (x k) h1231.xStar).adjoint w) u =
          inner ℝ w w := by
      -- Pair the range witness `w = Ares_k u` against `w` and move the operator to the active
      -- coordinate side.
      calc
        inner ℝ ((activeRestrictedJacobian problem (x k) h1231.xStar).adjoint w) u =
            inner ℝ w (activeRestrictedJacobian problem (x k) h1231.xStar u) := by
              simpa using
                (activeRestrictedJacobian problem (x k) h1231.xStar).adjoint_inner_left u w
        _ = inner ℝ w w := by rw [huw]
    calc
      ‖w‖ ^ (2 : ℕ) = |inner ℝ w w| := by
        rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖)]
      _ = |inner ℝ ((activeRestrictedJacobian problem (x k) h1231.xStar).adjoint w) u| := by
            rw [hInner]
      _ ≤ ‖(activeRestrictedJacobian problem (x k) h1231.xStar).adjoint w‖ * ‖u‖ := by
            simpa [mul_comm] using
              abs_real_inner_le_norm
                ((activeRestrictedJacobian problem (x k) h1231.xStar).adjoint w) u
      _ = ‖activeCoordinates problem h1231.xStar (Ak.adjoint p)‖ * ‖u‖ := by
            rw [hAdjointCoord]
      _ ≤ ‖Ak.adjoint p‖ * ‖u‖ := by
            gcongr
            exact norm_activeCoordinates_le problem h1231.xStar (Ak.adjoint p)
      _ = ‖u‖ * ‖Ak.adjoint p‖ := by ring
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    simp
  · have hw_ne : 0 ≠ ‖w‖ := by
      intro hw0
      apply hw
      exact hw0.symm
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) hw_ne
    have hu_nonneg : 0 ≤ ‖u‖ := norm_nonneg _
    have hAk_nonneg : 0 ≤ ‖Ak.adjoint p‖ := norm_nonneg _
    nlinarith [hLowerU, hSquare, hγ_pos, hw_pos, hu_nonneg, hAk_nonneg]

/-- Helper for Chapter12 Theorem 12.3.3: on the current kernel
`ker ((A(x_k))ᵀ)`, pairing with `W(xStar, λStar) z` can be read through the current nullspace
projection. -/
private lemma currentKernelQuadratic_eq_projectedInner
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n))
    (hz :
      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint z) = 0) :
    inner ℝ z (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z) =
      inner ℝ z
        ((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)) := by
  let Pk :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint.toLinearMap).ker
  have hz_mem : z ∈ K := by
    simpa [K, LinearMap.mem_ker] using hz
  have hFix : Pk z = z := by
    simpa [Pk] using
      problem.activeConstraintNullspaceProjection_fixesKer
        (x := x k) (xStar := h1231.xStar) z hz
  have hProjInner :
      inner ℝ (Pk z) (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z) =
        inner ℝ z
          (Pk (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)) := by
    -- Rewrite the owner projection as the ambient star projection before moving it across the
    -- inner product on the current kernel.
    have hPk :
        Pk = K.starProjection := by
      simpa [Pk, K] using
        (StandardPenaltyProblem.activeConstraintNullspaceProjection_eq_starProjection
          (problem := problem)
          (x := x k)
          (xStar := h1231.xStar))
    have hRaw :
        inner ℝ (K.starProjection z) (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z) =
          inner ℝ z
            (K.starProjection (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)) :=
      K.inner_starProjection_left_eq_right z
        (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)
    simpa [hPk] using hRaw
  -- Because `z` already lies in the current kernel, only the projected Hessian image contributes
  -- to the pairing.
  calc
    inner ℝ z (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z) =
        inner ℝ (Pk z) (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z) := by
          rw [hFix]
    _ =
        inner ℝ z
          (Pk (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)) := hProjInner

/-- Helper for Chapter12 Theorem 12.3.3: on the current kernel, the projected first coordinate of
the packed pair controls the frozen quadratic form by Cauchy-Schwarz. -/
private lemma currentKernelQuadratic_control
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ)
    (z : EuclideanSpace ℝ (Fin n))
    (hz :
      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint z) = 0) :
    |inner ℝ z (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)| ≤
      ‖z‖ *
        ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)‖ := by
  -- Route correction: normalize the quadratic form on the current kernel first, then apply the
  -- one-line Cauchy-Schwarz bound to the projected first coordinate.
  have hInner :
      inner ℝ z (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z) =
        inner ℝ z
          ((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)) :=
    currentKernelQuadratic_eq_projectedInner problem x h1231 k z hz
  calc
    |inner ℝ z (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)| =
        |inner ℝ z
          ((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z))| := by
              rw [hInner]
    _ ≤ ‖z‖ *
          ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
              (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z)‖ := by
            simpa using
              abs_real_inner_le_norm z
                ((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                  (problem.lagrangianHessianAt h1231.xStar h1231.lamStar z))

/-- Helper for Chapter12 Theorem 12.3.3: a convergent subsequence of vectors from the current
kernel remains in the frozen kernel in the limit once the active Jacobian perturbation vanishes. -/
private lemma currentKernelLimit_eq_zero_of_eventualAdjointZero
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    {kSub : ℕ → ℕ}
    (hkSub : StrictMono kSub)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)}
    (hzTendsto : Tendsto zSeq atTop (nhds z))
    (hKernel :
      ∀ j : ℕ,
        ((problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint
          (zSeq j)) = 0) :
    ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint z) = 0 := by
  let AStar :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian h1231.xStar h1231.xStar
  have hkSub_ge : ∀ j : ℕ, j ≤ kSub j := by
    intro j
    induction j with
    | zero =>
        exact Nat.zero_le _
    | succ j hj =>
        exact le_trans (Nat.succ_le_succ hj) (Nat.succ_le_of_lt (hkSub (Nat.lt_succ_self j)))
  have hkSub_tendsto : Tendsto kSub atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro N
    exact Filter.eventually_atTop.2 ⟨N, fun j hj ↦ le_trans hj (hkSub_ge j)⟩
  have hGradSubZero :
      Tendsto
        (fun j ↦ activeConstraintGradientDifferenceSum problem x h1231.xStar (kSub j))
        atTop
        (nhds (0 : ℝ)) := by
    convert
      (activeConstraintGradientDifferenceSum_tendsto_zero problem x h1231).comp hkSub_tendsto
        using 1
    funext j
    rfl
  have hNormBoundEventually : ∀ᶠ j in atTop, ‖zSeq j‖ ≤ ‖z‖ + 1 := by
    have hClose : ∀ᶠ j in atTop, zSeq j ∈ Metric.ball z 1 := by
      exact hzTendsto.eventually (Metric.ball_mem_nhds z zero_lt_one)
    filter_upwards [hClose] with j hj
    have hjNorm : ‖zSeq j - z‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hj
    have hTriangle : ‖zSeq j‖ ≤ ‖zSeq j - z‖ + ‖z‖ := by
      calc
        ‖zSeq j‖ = ‖(zSeq j - z) + z‖ := by abel_nf
        _ ≤ ‖zSeq j - z‖ + ‖z‖ := norm_add_le _ _
    linarith
  have hPerturbNormZero :
      Tendsto
        (fun j ↦
          ‖(((AStar - problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint)
              (zSeq j))‖)
        atTop
        (nhds (0 : ℝ)) := by
    have hUpperZero :
        Tendsto
          (fun j ↦
            activeConstraintGradientDifferenceSum problem x h1231.xStar (kSub j) *
              (‖z‖ + 1))
          atTop
          (nhds (0 : ℝ)) := by
      simpa using hGradSubZero.mul tendsto_const_nhds
    refine squeeze_zero' (Eventually.of_forall fun j ↦ norm_nonneg _) ?_ hUpperZero
    filter_upwards [hNormBoundEventually] with j hj
    have hApplyBound :
        ‖(((AStar - problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint)
            (zSeq j))‖ ≤
          activeConstraintGradientDifferenceSum problem x h1231.xStar (kSub j) *
            ‖zSeq j‖ := by
      simpa [AStar] using
        activeConstraintJacobianAdjoint_perturbation_le
          problem x h1231 (kSub j) (zSeq j)
    have hCoeff_nonneg :
        0 ≤ activeConstraintGradientDifferenceSum problem x h1231.xStar (kSub j) := by
      dsimp [activeConstraintGradientDifferenceSum]
      exact Finset.sum_nonneg fun i _ ↦ by
        split_ifs <;> positivity
    calc
      ‖(((AStar - problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint)
          (zSeq j))‖ ≤
          activeConstraintGradientDifferenceSum problem x h1231.xStar (kSub j) *
            ‖zSeq j‖ := hApplyBound
      _ ≤
          activeConstraintGradientDifferenceSum problem x h1231.xStar (kSub j) *
            (‖z‖ + 1) := by
              gcongr
  have hAStarNormZero :
      Tendsto
        (fun j ↦ ‖AStar.adjoint (zSeq j)‖)
        atTop
        (nhds (0 : ℝ)) := by
    have hEq :
        (fun j ↦ ‖AStar.adjoint (zSeq j)‖) =ᶠ[atTop]
          (fun j ↦
            ‖(((AStar - problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint)
                (zSeq j))‖) := by
      filter_upwards with j
      have hSplit :
          AStar.adjoint (zSeq j) =
            (((AStar - problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint)
                (zSeq j)) +
              ((problem.activeConstraintJacobian (x (kSub j)) h1231.xStar).adjoint
                (zSeq j)) := by
        simp [AStar, sub_eq_add_neg, add_comm, add_left_comm]
      rw [hSplit, hKernel j, add_zero]
    exact Tendsto.congr' hEq.symm hPerturbNormZero
  have hAStarZero :
      Tendsto (fun j ↦ AStar.adjoint (zSeq j)) atTop (nhds (0 : EuclideanSpace ℝ (Fin m))) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hAStarNormZero
  have hAStarLimit :
      Tendsto (fun j ↦ AStar.adjoint (zSeq j)) atTop (nhds (AStar.adjoint z)) :=
    (AStar.adjoint.continuous.tendsto z).comp hzTendsto
  -- The frozen adjoint sequence has two limits: continuity gives `AStarᵀ z`, while the
  -- perturbation estimate plus exact current-kernel vanishing gives `0`.
  have hLimitEq : AStar.adjoint z = 0 :=
    tendsto_nhds_unique hAStarLimit hAStarZero
  simpa [AStar] using hLimitEq

/-- Helper for Chapter12 Theorem 12.3.3: the packed current pair norm controls the orthogonal
projection complement because its second coordinate is the current Jacobian adjoint. -/
private lemma eventually_projectionComplement_le_currentPair
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ γ : ℝ,
      0 < γ ∧
        ∃ K : ℕ,
          ∀ {k : ℕ}, K ≤ k →
            ∀ p : EuclideanSpace ℝ (Fin n),
              γ * ‖p - problem.activeConstraintNullspaceProjection (x k) h1231.xStar p‖ ≤
                ‖WithLp.toLp 2
                    (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                        (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
                      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))‖ := by
  obtain ⟨γ, hγ_pos, K, hK⟩ :=
    eventually_projectionComplement_le_currentAdjoint problem x h1231
  refine ⟨γ, hγ_pos, K, ?_⟩
  intro k hk p
  let pair : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2
      (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
        ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))
  have hSecond :
      ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)‖ ≤ ‖pair‖ := by
    -- The second coordinate of the `L²` product norm is dominated by the whole packed norm.
    have hSnd : dist pair.snd 0 ≤ dist pair 0 := pair.dist_snd_le 0
    simpa [pair] using hSnd
  -- Chain the established current-adjoint lower bound with the coordinate domination.
  exact (hK hk p).trans hSecond

/-- Helper for Chapter12 Theorem 12.3.3: on a tail, the current packed operator
`p ↦ (P_k (WStar p), A(x_k)ᵀ p)` inherits a uniform lower norm bound from the frozen stacked
operator at `xStar`. -/
private lemma eventually_uniform_lowerBound_currentActiveWStarConstraintPair
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ η : ℝ,
      0 < η ∧
        ∃ K : ℕ,
          ∀ {k : ℕ}, K ≤ k →
            ∀ p : EuclideanSpace ℝ (Fin n),
              η * ‖p‖ ≤
                ‖WithLp.toLp 2
                    (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                        (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
                      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))‖ := by
  classical
  let WStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.lagrangianHessianAt h1231.xStar h1231.lamStar
  let pairNorm :
      ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k p ↦
      ‖WithLp.toLp 2
          (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar p),
            ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))‖
  obtain ⟨γ, hγ_pos, K, hLowerPair⟩ :=
    eventually_projectionComplement_le_currentPair problem x h1231
  -- Route correction: the moving projection `P_k` has no owner-level continuity API, so the
  -- right route is a normalized bad-sequence contradiction rather than an operator perturbation
  -- estimate.
  by_contra hNo
  have hBad :
      ∀ η : ℝ, 0 < η →
        ∀ N : ℕ,
          ∃ k : ℕ,
            N ≤ k ∧
              ∃ p : EuclideanSpace ℝ (Fin n), pairNorm k p < η * ‖p‖ := by
    intro η hη N
    by_contra hNoBad
    apply hNo
    refine ⟨η, hη, N, ?_⟩
    intro k hk p
    by_contra hlt
    exact hNoBad ⟨k, hk, p, lt_of_not_ge hlt⟩
  have hBadUnit :
      ∀ j N : ℕ,
        ∃ k : ℕ,
          N ≤ k ∧
            ∃ p : EuclideanSpace ℝ (Fin n),
              ‖p‖ = 1 ∧ pairNorm k p ≤ (((j : ℝ) + 1)⁻¹) := by
    intro j N
    obtain ⟨k, hk, p, hpBad⟩ :=
      hBad (((j : ℝ) + 1)⁻¹) (by positivity) N
    have hp_ne : p ≠ 0 := by
      intro hp0
      have : ¬ pairNorm k p < (((j : ℝ) + 1)⁻¹) * ‖p‖ := by
        simpa [pairNorm, hp0, WStar] using (lt_irrefl (0 : ℝ))
      exact this hpBad
    let q : EuclideanSpace ℝ (Fin n) := ‖p‖⁻¹ • p
    have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    have hq_norm : ‖q‖ = 1 := by
      calc
        ‖q‖ = ‖(‖p‖⁻¹ : ℝ)‖ * ‖p‖ := by
          simp [q, norm_smul]
        _ = ‖p‖⁻¹ * ‖p‖ := by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_norm_pos)]
        _ = 1 := by field_simp [hp_norm_pos.ne']
    have hq_small : pairNorm k q < (((j : ℝ) + 1)⁻¹) := by
      have hq_pair_base :
          (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar q),
            ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint q))) =
          ‖p‖⁻¹ •
            (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar p),
              ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p))) := by
        ext <;> simp [q, ContinuousLinearMap.map_smul]
      have hq_pair :
          WithLp.toLp 2
            (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar q),
              ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint q))) =
            ‖p‖⁻¹ •
              WithLp.toLp 2
                (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar p),
                  ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p))) := by
        rw [hq_pair_base]
        simpa using
          WithLp.toLp_smul (p := 2) ‖p‖⁻¹
            (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar p),
              ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))
      calc
        pairNorm k q =
            ‖WithLp.toLp 2
                (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar q),
                  ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint q)))‖ := by
              rfl
        _ =
            ‖‖p‖⁻¹ •
                WithLp.toLp 2
                  (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar p),
                    ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))‖ := by
              rw [hq_pair]
        _ = ‖p‖⁻¹ * pairNorm k p := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_norm_pos)]
        _ < ‖p‖⁻¹ * ((((j : ℝ) + 1)⁻¹) * ‖p‖) := by
              gcongr
        _ = (((j : ℝ) + 1)⁻¹) := by
              field_simp [hp_norm_pos.ne']
    refine ⟨k, hk, q, hq_norm, le_of_lt hq_small⟩
  choose badIndex badIndex_ge badPoint badPoint_unit badPoint_small using hBadUnit
  let κ : ℕ → ℕ := Nat.rec (badIndex 0 0) (fun j κj ↦ badIndex (j + 1) (κj + 1))
  let pSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
    Nat.rec (badPoint 0 0) (fun j _ ↦ badPoint (j + 1) (κ j + 1))
  have hκ_zero : κ 0 = badIndex 0 0 := by
    rfl
  have hκ_succ : ∀ j : ℕ, κ (j + 1) = badIndex (j + 1) (κ j + 1) := by
    intro j
    rfl
  have hpSeq_zero : pSeq 0 = badPoint 0 0 := by
    rfl
  have hpSeq_succ : ∀ j : ℕ, pSeq (j + 1) = badPoint (j + 1) (κ j + 1) := by
    intro j
    rfl
  have hκ_step : ∀ j : ℕ, κ j < κ (j + 1) := by
    intro j
    have hstep_ge : κ j + 1 ≤ κ (j + 1) := by
      rw [hκ_succ]
      exact badIndex_ge (j + 1) (κ j + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) hstep_ge
  have hκmono : StrictMono κ := strictMono_nat_of_lt_succ hκ_step
  have hκ_ge : ∀ j : ℕ, j ≤ κ j := by
    intro j
    induction j with
    | zero =>
        exact Nat.zero_le _
    | succ j hj =>
        exact le_trans (Nat.succ_le_succ hj) (Nat.succ_le_of_lt (hκ_step j))
  have hpSeq_unit : ∀ j : ℕ, ‖pSeq j‖ = 1 := by
    intro j
    cases j with
    | zero =>
        rw [hpSeq_zero]
        exact badPoint_unit 0 0
    | succ j =>
        rw [hpSeq_succ]
        exact badPoint_unit (j + 1) (κ j + 1)
  have hpSeq_small :
      ∀ j : ℕ, pairNorm (κ j) (pSeq j) ≤ (((j : ℝ) + 1)⁻¹) := by
    intro j
    cases j with
    | zero =>
        rw [hκ_zero, hpSeq_zero]
        exact badPoint_small 0 0
    | succ j =>
        rw [hκ_succ, hpSeq_succ]
        simpa [add_assoc] using badPoint_small (j + 1) (κ j + 1)
  have hInvZero :
      Tendsto (fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹)) atTop (nhds (0 : ℝ)) := by
    have hSuccNat : Tendsto (fun j : ℕ ↦ j + 1) atTop atTop := by
      simpa using tendsto_add_atTop_nat 1
    have hNat :
        Tendsto (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hSuccNat
    have hEq :
        (fun j : ℕ ↦ (((j : ℝ) + 1)⁻¹)) = fun j ↦ ((((j + 1 : ℕ) : ℝ))⁻¹) := by
      funext j
      norm_num [Nat.cast_add]
    rw [hEq]
    exact tendsto_inv_atTop_zero.comp hNat
  have hBadPairZero :
      Tendsto (fun j : ℕ ↦ pairNorm (κ j) (pSeq j)) atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero' (Eventually.of_forall fun j ↦ norm_nonneg _) ?_ hInvZero
    exact Eventually.of_forall hpSeq_small
  let zSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦
      (problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar) (pSeq j)
  let wSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ pSeq j - zSeq j
  have hGammaNormWZero :
      Tendsto (fun j : ℕ ↦ γ * ‖wSeq j‖) atTop (nhds (0 : ℝ)) := by
    have hTailLower : ∀ᶠ j in atTop, γ * ‖wSeq j‖ ≤ pairNorm (κ j) (pSeq j) := by
      have hTailIndex : ∀ᶠ j in atTop, K ≤ κ j := by
        exact Filter.eventually_atTop.2 ⟨K, fun j hj ↦ le_trans hj (hκ_ge j)⟩
      filter_upwards [hTailIndex] with j hj
      simpa [wSeq, zSeq] using hLowerPair hj (pSeq j)
    refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg hγ_pos.le (norm_nonneg _)) ?_
      hInvZero
    filter_upwards [hTailLower] with j hj
    exact hj.trans (hpSeq_small j)
  have hWNormZero :
      Tendsto (fun j : ℕ ↦ ‖wSeq j‖) atTop (nhds (0 : ℝ)) := by
    have hScaled :
        Tendsto (fun j : ℕ ↦ γ⁻¹ * (γ * ‖wSeq j‖)) atTop (nhds (0 : ℝ)) := by
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ γ⁻¹) atTop (nhds γ⁻¹)).mul
          hGammaNormWZero
    convert hScaled using 1
    funext j
    field_simp [hγ_pos.ne']
  have hWZero :
      Tendsto wSeq atTop (nhds (0 : EuclideanSpace ℝ (Fin n))) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hWNormZero
  have hProjectionLe :
      ∀ j : ℕ, ∀ q : EuclideanSpace ℝ (Fin n),
        ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar) q‖ ≤ ‖q‖ := by
    intro j q
    let Ksub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      ((problem.activeConstraintJacobian (x (κ j)) h1231.xStar).adjoint.toLinearMap).ker
    calc
      ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar) q‖ =
          ‖Ksub.starProjection q‖ := by
            have hPk :
                problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar =
                  Ksub.starProjection := by
              simpa [Ksub] using
                (StandardPenaltyProblem.activeConstraintNullspaceProjection_eq_starProjection
                  (problem := problem)
                  (x := x (κ j))
                  (xStar := h1231.xStar))
            rw [hPk]
      _ ≤ ‖q‖ := Ksub.norm_starProjection_apply_le q
  have hzSeq_closedBall :
      ∀ j : ℕ, zSeq j ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro j
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖zSeq j - 0‖ = ‖zSeq j‖ := by simp
      _ ≤ ‖pSeq j‖ := by
        simpa [zSeq] using hProjectionLe j (pSeq j)
      _ = 1 := hpSeq_unit j
  obtain ⟨z, hz_mem, χ, hχmono, hzTendsto⟩ :
      ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∃ χ : ℕ → ℕ, StrictMono χ ∧
          Tendsto (fun j : ℕ ↦ zSeq (χ j)) atTop (nhds z) := by
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hzSeq_closedBall
  have hNormDiff :
      ∀ j : ℕ, |1 - ‖zSeq j‖| ≤ ‖wSeq j‖ := by
    intro j
    calc
      |1 - ‖zSeq j‖| = |‖pSeq j‖ - ‖zSeq j‖| := by rw [hpSeq_unit j]
      _ ≤ ‖pSeq j - zSeq j‖ := abs_norm_sub_norm_le (pSeq j) (zSeq j)
      _ = ‖wSeq j‖ := by simp [wSeq]
  have hAbsNormZero :
      Tendsto (fun j : ℕ ↦ |1 - ‖zSeq (χ j)‖|) atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero' (Eventually.of_forall fun j ↦ abs_nonneg _) ?_
      (hWNormZero.comp hχmono.tendsto_atTop)
    exact Eventually.of_forall fun j ↦ hNormDiff (χ j)
  have hNormDiffZero :
      Tendsto (fun j : ℕ ↦ 1 - ‖zSeq (χ j)‖) atTop (nhds (0 : ℝ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa [Real.norm_eq_abs] using hAbsNormZero
  have hNormToOne :
      Tendsto (fun j : ℕ ↦ ‖zSeq (χ j)‖) atTop (nhds (1 : ℝ)) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).sub hNormDiffZero
  have hNormToLimit :
      Tendsto (fun j : ℕ ↦ ‖zSeq (χ j)‖) atTop (nhds ‖z‖) := by
    exact (continuous_norm.continuousAt.tendsto.comp hzTendsto)
  have hz_norm : ‖z‖ = 1 := tendsto_nhds_unique hNormToLimit hNormToOne
  have hz_ne : z ≠ 0 := by
    intro hz0
    have : ‖z‖ = 0 := by simpa [hz0]
    linarith [hz_norm]
  have hKernelSub :
      ∀ j : ℕ,
        ((problem.activeConstraintJacobian (x ((κ ∘ χ) j)) h1231.xStar).adjoint
          ((fun t : ℕ ↦ zSeq (χ t)) j)) = 0 := by
    intro j
    simpa [Function.comp, zSeq] using
      (problem.activeConstraintNullspaceProjection_mapsToKer
        (x := x (κ (χ j))) (xStar := h1231.xStar) (p := pSeq (χ j)))
  have hFrozenAdjZero :
      ((problem.activeConstraintJacobian h1231.xStar h1231.xStar).adjoint z) = 0 := by
    exact
      currentKernelLimit_eq_zero_of_eventualAdjointZero
        problem x h1231 (kSub := κ ∘ χ) (hkSub := hκmono.comp hχmono)
        (zSeq := fun j : ℕ ↦ zSeq (χ j)) (z := z) hzTendsto hKernelSub
  have hOrth :
      problem.activeConstraintOrthogonal h1231.xStar z :=
    activeConstraintOrthogonal_of_activeConstraintJacobianAdjoint_eq_zero
      problem h1231.xStar z hFrozenAdjZero
  have hFirstCoordinateLe :
      ∀ j : ℕ,
        ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
            (WStar (pSeq j))‖ ≤
          pairNorm (κ j) (pSeq j) := by
    intro j
    let pair : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2
        (((problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
            (WStar (pSeq j)),
          ((problem.activeConstraintJacobian (x (κ j)) h1231.xStar).adjoint (pSeq j))))
    have hFst : dist pair.fst 0 ≤ dist pair 0 := pair.dist_fst_le 0
    simpa [pairNorm, pair] using hFst
  have hFirstBound :
      ∀ j : ℕ,
        ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
            (WStar (zSeq j))‖ ≤
          pairNorm (κ j) (pSeq j) + ‖WStar‖ * ‖wSeq j‖ := by
    intro j
    calc
      ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
          (WStar (zSeq j))‖ =
          ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
              (WStar (pSeq j) - WStar (wSeq j))‖ := by
                simp [wSeq, zSeq, WStar]
      _ =
          ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
              (WStar (pSeq j)) -
            (problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
              (WStar (wSeq j))‖ := by
                simp
      _ ≤
          ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
              (WStar (pSeq j))‖ +
            ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
              (WStar (wSeq j))‖ := by
                exact norm_sub_le _ _
      _ ≤ pairNorm (κ j) (pSeq j) + ‖WStar (wSeq j)‖ := by
            have hFirst :
                ‖(problem.activeConstraintNullspaceProjection (x (κ j)) h1231.xStar)
                    (WStar (pSeq j))‖ ≤
                  pairNorm (κ j) (pSeq j) :=
              hFirstCoordinateLe j
            exact add_le_add hFirst (hProjectionLe j (WStar (wSeq j)))
      _ ≤ pairNorm (κ j) (pSeq j) + ‖WStar‖ * ‖wSeq j‖ := by
            gcongr
            exact WStar.le_opNorm (wSeq j)
  have hWScaledZero :
      Tendsto (fun j : ℕ ↦ ‖WStar‖ * ‖wSeq (χ j)‖) atTop (nhds (0 : ℝ)) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖WStar‖) atTop (nhds ‖WStar‖)).mul
        (hWNormZero.comp hχmono.tendsto_atTop)
  have hFirstNormZero :
      Tendsto
        (fun j : ℕ ↦
          ‖(problem.activeConstraintNullspaceProjection (x (κ (χ j))) h1231.xStar)
              (WStar (zSeq (χ j)))‖)
        atTop
        (nhds (0 : ℝ)) := by
    have hUpperZero :
        Tendsto
          (fun j : ℕ ↦ pairNorm (κ (χ j)) (pSeq (χ j)) + ‖WStar‖ * ‖wSeq (χ j)‖)
          atTop
          (nhds (0 : ℝ)) := by
      simpa using (hBadPairZero.comp hχmono.tendsto_atTop).add hWScaledZero
    refine squeeze_zero' (Eventually.of_forall fun j ↦ norm_nonneg _) ?_ hUpperZero
    exact Eventually.of_forall fun j ↦ hFirstBound (χ j)
  have hNormZSubLe :
      ∀ j : ℕ, ‖zSeq (χ j)‖ ≤ 1 := by
    intro j
    have hzBall := hzSeq_closedBall (χ j)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hzBall
  have hQuadraticAbsZero :
      Tendsto
        (fun j : ℕ ↦
          |inner ℝ (zSeq (χ j)) (WStar (zSeq (χ j)))|)
        atTop
        (nhds (0 : ℝ)) := by
    refine squeeze_zero' (Eventually.of_forall fun j ↦ abs_nonneg _) ?_ hFirstNormZero
    exact Eventually.of_forall fun j ↦ by
      have hControl :
          |inner ℝ (zSeq (χ j)) (WStar (zSeq (χ j)))| ≤
            ‖zSeq (χ j)‖ *
              ‖(problem.activeConstraintNullspaceProjection (x (κ (χ j))) h1231.xStar)
                  (WStar (zSeq (χ j)))‖ := by
        simpa [WStar] using
          currentKernelQuadratic_control
            problem x h1231 (κ (χ j)) (zSeq (χ j))
            (by simpa [Function.comp] using hKernelSub j)
      have hFirstNonneg :
          0 ≤
            ‖(problem.activeConstraintNullspaceProjection (x (κ (χ j))) h1231.xStar)
                (WStar (zSeq (χ j)))‖ := norm_nonneg _
      nlinarith [hControl, hNormZSubLe j, hFirstNonneg]
  have hQuadraticZero :
      Tendsto
        (fun j : ℕ ↦ inner ℝ (zSeq (χ j)) (WStar (zSeq (χ j))))
        atTop
        (nhds (0 : ℝ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa [Real.norm_eq_abs] using hQuadraticAbsZero
  have hQuadraticLimit :
      Tendsto
        (fun j : ℕ ↦ inner ℝ (zSeq (χ j)) (WStar (zSeq (χ j))))
        atTop
        (nhds (inner ℝ z (WStar z))) := by
    exact hzTendsto.inner ((WStar.continuous.tendsto z).comp hzTendsto)
  have hInnerZero : inner ℝ z (WStar z) = 0 :=
    tendsto_nhds_unique hQuadraticLimit hQuadraticZero
  have hQuadraticOwnerZero :
      problem.lagrangianHessianQuadratic h1231.xStar h1231.lamStar z = 0 := by
    rw [problem.lagrangianHessianQuadratic_eq_dotProduct_lagrangianHessianAt]
    calc
      dotProduct z (WStar z) = inner ℝ z (WStar z) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct_comm]
      _ = 0 := hInnerZero
  exact (h1231.lagrangianHessianQuadratic_nondegenerate z hz_ne hOrth) hQuadraticOwnerZero

/-- Helper for Chapter12 Theorem 12.3.3: on a tail, the current packed operator
`p ↦ (P_k (WStar p), A(x_k)ᵀ p)` is uniformly bounded above by one fixed multiple of `‖p‖`. -/
private lemma currentActiveWStarConstraintPair_eventually_bounded
    (problem : StandardPenaltyProblem n m)
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x) :
    ∃ C : ℝ,
      0 < C ∧
        ∃ K : ℕ,
          ∀ {k : ℕ}, K ≤ k →
            ∀ p : EuclideanSpace ℝ (Fin n),
              ‖WithLp.toLp 2
                  (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                      (problem.lagrangianHessianAt h1231.xStar h1231.lamStar p),
                    ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))‖ ≤
                C * ‖p‖ := by
  let AStar :
      EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintJacobian h1231.xStar h1231.xStar
  let WStar :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.lagrangianHessianAt h1231.xStar h1231.lamStar
  let gradDiffSum : ℕ → ℝ := activeConstraintGradientDifferenceSum problem x h1231.xStar
  have hGradDiffZero :
      Tendsto gradDiffSum atTop (nhds (0 : ℝ)) := by
    simpa [gradDiffSum] using
      activeConstraintGradientDifferenceSum_tendsto_zero problem x h1231
  have hGradDiffEventually :
      ∀ᶠ k in atTop, gradDiffSum k ≤ 1 := by
    have hEventuallyLt :
        ∀ᶠ k in atTop, gradDiffSum k < 1 := by
      exact hGradDiffZero.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hEventuallyLt] with k hk
    exact le_of_lt hk
  let C : ℝ := ‖WStar‖ + ‖AStar.adjoint‖ + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hGradDiffEventually
  refine ⟨C, hC_pos, K, ?_⟩
  intro k hk p
  let Pk :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
  let Ksub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint.toLinearMap).ker
  have hFirstProjection :
      ‖Pk (WStar p)‖ ≤ ‖WStar p‖ := by
    -- Rewrite the Chapter 12 projection owner to the ambient orthogonal projection before using
    -- the standard contraction estimate.
    calc
      ‖Pk (WStar p)‖ = ‖Ksub.starProjection (WStar p)‖ := by
        have hPk :
            Pk = Ksub.starProjection := by
          simpa [Pk, Ksub] using
            (StandardPenaltyProblem.activeConstraintNullspaceProjection_eq_starProjection
              (problem := problem) (x := x k) (xStar := h1231.xStar))
        rw [hPk]
      _ ≤ ‖WStar p‖ := Ksub.norm_starProjection_apply_le _
  have hFirst :
      ‖Pk (WStar p)‖ ≤ ‖WStar‖ * ‖p‖ := by
    calc
      ‖Pk (WStar p)‖ ≤ ‖WStar p‖ := hFirstProjection
      _ ≤ ‖WStar‖ * ‖p‖ := WStar.le_opNorm p
  have hSecondSplit :
      ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p) =
        AStar.adjoint p -
          (((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint) p) := by
    simp [AStar]
  have hSecondPerturb :
      ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint) p)‖ ≤
        gradDiffSum k * ‖p‖ := by
    simpa [gradDiffSum] using
      activeConstraintJacobianAdjoint_perturbation_le problem x h1231 k p
  have hSecond :
      ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)‖ ≤
        (‖AStar.adjoint‖ + 1) * ‖p‖ := by
    have hGradDiffLeOne : gradDiffSum k ≤ 1 := hK k hk
    calc
      ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)‖ =
          ‖AStar.adjoint p -
              (((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint) p)‖ := by
            rw [hSecondSplit]
      _ ≤ ‖AStar.adjoint p‖ +
            ‖(((AStar - problem.activeConstraintJacobian (x k) h1231.xStar).adjoint) p)‖ := by
              exact norm_sub_le _ _
      _ ≤ ‖AStar.adjoint‖ * ‖p‖ + gradDiffSum k * ‖p‖ := by
            gcongr
            exact AStar.adjoint.le_opNorm p
      _ ≤ ‖AStar.adjoint‖ * ‖p‖ + 1 * ‖p‖ := by
            gcongr
      _ = (‖AStar.adjoint‖ + 1) * ‖p‖ := by ring
  -- Control the stacked `WithLp` norm by the sum of the two coordinate bounds.
  calc
    ‖WithLp.toLp 2
        (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar) (WStar p),
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)))‖ ≤
        ‖Pk (WStar p)‖ +
          ‖((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint p)‖ := by
            exact withLpPair_norm_le _ _
    _ ≤ ‖WStar‖ * ‖p‖ + (‖AStar.adjoint‖ + 1) * ‖p‖ := by
          gcongr
    _ = C * ‖p‖ := by
          dsimp [C]
          ring

/-- Helper for Chapter12 Theorem 12.3.3: whenever `‖d k‖ ≠ 0`, the deviation of the iterate-error
ratio `‖x k - xStar‖ / ‖d k‖` from `1` is bounded by the SQP step ratio
`‖x k + d k - xStar‖ / ‖d k‖`. -/
private lemma iterateErrorNormRatioDeviation_le_stepErrorOverStepRatio
    {E : Type*} [NormedAddCommGroup E]
    (x d : ℕ → E) (xStar : E) {k : ℕ}
    (hk : ‖d k‖ ≠ 0) :
    ‖(‖x k - xStar‖ / ‖d k‖) - 1‖ ≤ ‖x k + d k - xStar‖ / ‖d k‖ := by
  have hk_pos : 0 < ‖d k‖ :=
    lt_of_le_of_ne (norm_nonneg _) hk.symm
  have hnormDiff :
      |‖x k - xStar‖ - ‖d k‖| ≤ ‖x k + d k - xStar‖ := by
    calc
      |‖x k - xStar‖ - ‖d k‖| = |‖xStar - x k‖ - ‖d k‖| := by
        rw [norm_sub_rev]
      _ ≤ ‖(xStar - x k) - d k‖ := abs_norm_sub_norm_le (xStar - x k) (d k)
      _ = ‖x k + d k - xStar‖ := by
        calc
          ‖(xStar - x k) - d k‖ = ‖-(x k + d k - xStar)‖ := by
            congr 1
            abel
          _ = ‖x k + d k - xStar‖ := norm_neg _
  -- Normalize the ratio difference into a single quotient and divide the norm-difference bound
  -- by the positive denominator `‖d k‖`.
  calc
    ‖(‖x k - xStar‖ / ‖d k‖) - 1‖ =
        |‖x k - xStar‖ - ‖d k‖| / ‖d k‖ := by
          rw [Real.norm_eq_abs]
          have hratio :
              ‖x k - xStar‖ / ‖d k‖ - 1 =
                (‖x k - xStar‖ - ‖d k‖) / ‖d k‖ := by
            field_simp [hk]
          rw [hratio, abs_div, abs_of_pos hk_pos]
    _ ≤ ‖x k + d k - xStar‖ / ‖d k‖ := by
          exact div_le_div_of_nonneg_right hnormDiff hk_pos.le
    _ = ‖x k + d k - xStar‖ / ‖d k‖ := rfl

/-- Helper for Chapter12 Theorem 12.3.3: the theorem-surface current pair minus the projected
Hessian-error pair is definitionally the stacked remainder already controlled by
`stackedCurrentPair_stepError_isLittleO`. -/
private lemma currentPair_sub_projectedErrorPair_eq_stackedRemainder
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ) :
    WithLp.toLp 2
        (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k + d k - h1231.xStar)),
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k + d k - h1231.xStar)))) -
      WithLp.toLp 2
        ((-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))),
          (0 : EuclideanSpace ℝ (Fin m)))) =
    WithLp.toLp 2
      (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar
              (x k + d k - h1231.xStar)) -
          (-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
              ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)))),
        ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
            (x k + d k - h1231.xStar)) - 0 )) := by
  -- Normalize the theorem surface with one owner-level `WithLp.toLp_sub` rewrite so the main
  -- theorem never has to unfold the packed subtraction inline again.
  rw [← WithLp.toLp_sub]
  rfl

/-- Helper for Chapter12 Theorem 12.3.3: the projected Hessian-error pair has exactly the norm of
its first coordinate because the second coordinate is zero. -/
private lemma norm_projectedErrorPair_eq
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ) :
    ‖WithLp.toLp 2
        ((-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))),
          (0 : EuclideanSpace ℝ (Fin m))))‖ =
      ‖(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
          ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)))‖ := by
  -- The source ratio `(12.3.12)` lives in the first coordinate of the packed pair.
  rw [WithLp.norm_toLp_fst 2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))]
  simpa [ContinuousLinearMap.map_sub] using
    norm_neg
      ((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
        ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)))

/-- Helper for Chapter12 Theorem 12.3.3: a superlinearly convergent SQP step forces the
projected Hessian-model error ratio `(12.3.12)` to vanish. -/
private lemma projectedHessianErrorRatio_tendsto_zero_of_superlinearStep
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedHessianErrorRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0)
    (hStep : HasSuperlinearlyConvergentStep x d h1231.xStar) :
    Tendsto
      (sqpProjectedHessianErrorRatio
        (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
        B
        (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
        d)
      atTop
      (nhds (0 : ℝ)) := by
  let xErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - h1231.xStar
  let stepErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k + d k - h1231.xStar
  let currentPair :
      ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦
      WithLp.toLp 2
        (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar (stepErr k)),
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint (stepErr k))))
  let projectedErrorPair :
      ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦
      WithLp.toLp 2
        ((-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))),
          (0 : EuclideanSpace ℝ (Fin m))))
  let iterateDenRatio : ℕ → ℝ := fun k ↦ ‖xErr k‖
  let currentRatio : ℕ → ℝ := fun k ↦ ‖currentPair k‖ / iterateDenRatio k
  let projectedOverIterateRatio : ℕ → ℝ := fun k ↦ ‖projectedErrorPair k‖ / iterateDenRatio k
  let remainderRatio : ℕ → ℝ := fun k ↦ ‖currentPair k - projectedErrorPair k‖ / iterateDenRatio k
  let hessianRatio :=
    sqpProjectedHessianErrorRatio
      (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
      B
      (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
      d
  have hRemainderLittle :
      (fun k ↦ ‖currentPair k - projectedErrorPair k‖) =o[atTop] iterateDenRatio := by
    -- Normalize the theorem surface once through the owner-level packed-subtraction bridge so the
    -- final argument can work only with packed norms.
    have hEq :
        (fun k ↦ ‖currentPair k - projectedErrorPair k‖) =ᶠ[atTop]
          (fun k ↦
            ‖WithLp.toLp 2
                (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                    (problem.lagrangianHessianAt h1231.xStar h1231.lamStar (x k + d k - h1231.xStar)),
                  ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
                    (x k + d k - h1231.xStar)))) -
              WithLp.toLp 2
                ((-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
                    ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))),
                  (0 : EuclideanSpace ℝ (Fin m))))‖) := by
      filter_upwards with k
      exact congrArg norm (currentPair_sub_projectedErrorPair_eq_stackedRemainder problem x d B h1231 k)
    exact
      (stackedCurrentPair_stepError_isLittleO
          problem x d B h1231 hBselfAdjoint hAssumption1232).congr'
        hEq
        (Filter.Eventually.of_forall fun k ↦ by
          simp [iterateDenRatio, xErr])
  have hRemainderCompat :
      ∀ᶠ k in atTop, iterateDenRatio k = 0 → ‖currentPair k - projectedErrorPair k‖ = 0 := by
    -- The iterate denominator is eventually nonzero, so the ratio form of the packed remainder is
    -- legitimate on the theorem tail.
    filter_upwards [hStepRatioDenominator_ne] with k hk hkZero
    exact False.elim (hk hkZero)
  have hRemainderRatioZero :
      Tendsto remainderRatio atTop (nhds (0 : ℝ)) := by
    simpa [remainderRatio, iterateDenRatio] using
      (Asymptotics.isLittleO_iff_tendsto' hRemainderCompat).mp hRemainderLittle
  obtain ⟨C, hC_pos, K, hCurrentBound⟩ :=
    currentActiveWStarConstraintPair_eventually_bounded problem x h1231
  have hCurrentRatioZero :
      Tendsto currentRatio atTop (nhds (0 : ℝ)) := by
    have hUpperTendsto :
        Tendsto (fun k ↦ C * sqpStepErrorRatio x d h1231.xStar k) atTop (nhds (0 : ℝ)) := by
      simpa using (tendsto_const_nhds.mul hStep)
    -- The current packed pair is uniformly bounded by the step error, so superlinear steps
    -- force the current packed ratio over `‖x_k - x*‖` to vanish.
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hUpperTendsto
    filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hk⟩, hStepRatioDenominator_ne] with
      k hkK hkDen
    have hden_pos : 0 < iterateDenRatio k := lt_of_le_of_ne (norm_nonneg _) hkDen.symm
    have hBound := hCurrentBound hkK (stepErr k)
    calc
      currentRatio k ≤ (C * ‖stepErr k‖) / iterateDenRatio k := by
        exact div_le_div_of_nonneg_right hBound hden_pos.le
      _ = C * sqpStepErrorRatio x d h1231.xStar k := by
        simp [currentRatio, iterateDenRatio, stepErr, xErr, sqpStepErrorRatio,
          mul_div_assoc]
  have hRatioDiffBound :
      ∀ᶠ k in atTop,
        |currentRatio k - projectedOverIterateRatio k| ≤ remainderRatio k := by
    -- The projected-error ratio differs from the current packed ratio only by the packed
    -- remainder from `(12.3.18)`.
    filter_upwards [hStepRatioDenominator_ne] with k hkDen
    have hden_pos : 0 < iterateDenRatio k := lt_of_le_of_ne (norm_nonneg _) hkDen.symm
    have hNormDiff :
        |‖currentPair k‖ - ‖projectedErrorPair k‖| ≤ ‖currentPair k - projectedErrorPair k‖ := by
      exact abs_norm_sub_norm_le (currentPair k) (projectedErrorPair k)
    have hQuot :
        currentRatio k - projectedOverIterateRatio k =
          (‖currentPair k‖ - ‖projectedErrorPair k‖) / iterateDenRatio k := by
      dsimp [currentRatio, projectedOverIterateRatio, iterateDenRatio]
      field_simp [hkDen]
    calc
      |currentRatio k - projectedOverIterateRatio k| =
          |‖currentPair k‖ - ‖projectedErrorPair k‖| / iterateDenRatio k := by
            rw [hQuot, abs_div, abs_of_pos hden_pos]
      _ ≤ ‖currentPair k - projectedErrorPair k‖ / iterateDenRatio k := by
            exact div_le_div_of_nonneg_right hNormDiff hden_pos.le
      _ = remainderRatio k := rfl
  have hRatioDiffAbsZero :
      Tendsto (fun k ↦ |currentRatio k - projectedOverIterateRatio k|) atTop (nhds (0 : ℝ)) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ abs_nonneg _) hRatioDiffBound
      hRemainderRatioZero
  have hRatioDiffZero :
      Tendsto (fun k ↦ currentRatio k - projectedOverIterateRatio k) atTop (nhds (0 : ℝ)) := by
    exact tendsto_zero_iff_norm_tendsto_zero.2 <| by
      simpa [Real.norm_eq_abs] using hRatioDiffAbsZero
  have hProjectedOverIterateZero :
      Tendsto projectedOverIterateRatio atTop (nhds (0 : ℝ)) := by
    have hTailRaw :
        Tendsto
          (fun k ↦ currentRatio k - (currentRatio k - projectedOverIterateRatio k))
          atTop
          (nhds (0 : ℝ)) := by
      simpa using hCurrentRatioZero.sub hRatioDiffZero
    have hEq :
        (fun k ↦ currentRatio k - (currentRatio k - projectedOverIterateRatio k)) =ᶠ[atTop]
          projectedOverIterateRatio := by
      exact Filter.Eventually.of_forall fun k ↦ by ring
    exact Filter.Tendsto.congr' hEq hTailRaw
  have hStepNormRatioOne :
      Tendsto (fun k ↦ ‖d k‖ / iterateDenRatio k) atTop (nhds (1 : ℝ)) :=
    stepNormRatio_tendsto_one_of_superlinearStep x d h1231.xStar hStep hStepRatioDenominator_ne
  have hInvStepNormRatioOne :
      Tendsto (fun k ↦ (‖d k‖ / iterateDenRatio k)⁻¹) atTop (nhds (1 : ℝ)) := by
    simpa using Tendsto.inv₀ hStepNormRatioOne (by norm_num)
  have hHessianFactorEq :
      hessianRatio =ᶠ[atTop]
        fun k ↦ projectedOverIterateRatio k * (‖d k‖ / iterateDenRatio k)⁻¹ := by
    -- The displayed ratio `(12.3.12)` is the projected packed first coordinate, now multiplied
    -- by the inverse step/iterate norm ratio.
    filter_upwards [hStepRatioDenominator_ne, hProjectedHessianErrorRatioDenominator_ne] with
      k hkIter hkStep
    have hPairRatio :
        hessianRatio k = ‖projectedErrorPair k‖ / ‖d k‖ := by
      dsimp [hessianRatio]
      rw [sqpProjectedHessianErrorRatio_apply,
        norm_projectedErrorPair_eq problem x d B h1231 k]
    have hMulEq :
        projectedOverIterateRatio k * (‖d k‖ / iterateDenRatio k)⁻¹ =
          ‖projectedErrorPair k‖ / ‖d k‖ := by
      dsimp [projectedOverIterateRatio, iterateDenRatio]
      field_simp [hkIter, hkStep]
      rw [mul_div_assoc, div_self hkIter, mul_one]
    exact hPairRatio.trans hMulEq.symm
  have hScaledProjectedZero :
      Tendsto
        (fun k ↦ projectedOverIterateRatio k * (‖d k‖ / iterateDenRatio k)⁻¹)
        atTop
        (nhds (0 : ℝ)) := by
    simpa using hProjectedOverIterateZero.mul hInvStepNormRatioOne
  exact Filter.Tendsto.congr' hHessianFactorEq.symm hScaledProjectedZero

/-- Helper for Chapter12 Theorem 12.3.3: if the projected Hessian-model error ratio `(12.3.12)`
tends to `0`, then the SQP step ratio `(12.3.11)` is superlinearly convergent. -/
private lemma superlinearStep_of_projectedHessianErrorRatio_tendsto_zero
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedHessianErrorRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0)
    (hHessian :
      Tendsto
        (sqpProjectedHessianErrorRatio
          (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          B
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
          d)
        atTop
        (nhds (0 : ℝ))) :
    HasSuperlinearlyConvergentStep x d h1231.xStar := by
  let xErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k - h1231.xStar
  let stepErr : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ x k + d k - h1231.xStar
  let currentPair :
      ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦
      WithLp.toLp 2
        (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
            (problem.lagrangianHessianAt h1231.xStar h1231.lamStar (stepErr k)),
          ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint (stepErr k))))
  let projectedErrorPair :
      ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    fun k ↦
      WithLp.toLp 2
        ((-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
            ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))),
          (0 : EuclideanSpace ℝ (Fin m))))
  let iterateDenRatio : ℕ → ℝ := fun k ↦ ‖xErr k‖
  let remainderRatio : ℕ → ℝ := fun k ↦ ‖currentPair k - projectedErrorPair k‖ / iterateDenRatio k
  let hessianRatio :=
    sqpProjectedHessianErrorRatio
      (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
      B
      (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
      d
  have hRemainderLittle :
      (fun k ↦ ‖currentPair k - projectedErrorPair k‖) =o[atTop] iterateDenRatio := by
    -- Normalize the theorem surface once through the owner-level packed-subtraction bridge so the
    -- final argument can work only with packed norms.
    have hEq :
        (fun k ↦ ‖currentPair k - projectedErrorPair k‖) =ᶠ[atTop]
          (fun k ↦
            ‖WithLp.toLp 2
                (((problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
                    (problem.lagrangianHessianAt h1231.xStar h1231.lamStar (x k + d k - h1231.xStar)),
                  ((problem.activeConstraintJacobian (x k) h1231.xStar).adjoint
                    (x k + d k - h1231.xStar)))) -
              WithLp.toLp 2
                ((-(problem.activeConstraintNullspaceProjection (x k) h1231.xStar
                    ((B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k))),
                  (0 : EuclideanSpace ℝ (Fin m))))‖) := by
      filter_upwards with k
      exact congrArg norm (currentPair_sub_projectedErrorPair_eq_stackedRemainder problem x d B h1231 k)
    exact
      (stackedCurrentPair_stepError_isLittleO
          problem x d B h1231 hBselfAdjoint hAssumption1232).congr'
        hEq
        (Filter.Eventually.of_forall fun k ↦ by
          simp [iterateDenRatio, xErr])
  have hRemainderCompat :
      ∀ᶠ k in atTop, iterateDenRatio k = 0 → ‖currentPair k - projectedErrorPair k‖ = 0 := by
    -- The iterate denominator is eventually nonzero, so the ratio form of the packed remainder is
    -- legitimate on the theorem tail.
    filter_upwards [hStepRatioDenominator_ne] with k hk hkZero
    exact False.elim (hk hkZero)
  have hRemainderRatioZero :
      Tendsto remainderRatio atTop (nhds (0 : ℝ)) := by
    simpa [remainderRatio, iterateDenRatio] using
      (Asymptotics.isLittleO_iff_tendsto' hRemainderCompat).mp hRemainderLittle
  obtain ⟨η, hη_pos, K, hLower⟩ :=
    eventually_uniform_lowerBound_currentActiveWStarConstraintPair problem x h1231
  have hSmallHessian :
      ∀ᶠ k in atTop, hessianRatio k ≤ η / 2 := by
    have hEventuallyLt :
        ∀ᶠ k in atTop, hessianRatio k < η / 2 := by
      exact hHessian.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 2))
    filter_upwards [hEventuallyLt] with k hk
    exact le_of_lt hk
  have hUpperTendsto :
      Tendsto (fun k ↦ (2 / η) * (hessianRatio k + remainderRatio k)) atTop (nhds (0 : ℝ)) := by
    -- After the lower bound absorbs the step-ratio term on the left, the remaining upper bound
    -- is a fixed multiple of the projected Hessian ratio plus the packed remainder ratio.
    simpa [mul_add] using (tendsto_const_nhds.mul (hHessian.add hRemainderRatioZero))
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by
    dsimp [sqpStepErrorRatio]
    positivity) ?_ hUpperTendsto
  filter_upwards
    [Filter.eventually_atTop.2 ⟨K, fun k hk ↦ hk⟩, hStepRatioDenominator_ne,
      hProjectedHessianErrorRatioDenominator_ne, hSmallHessian] with
    k hkK hkIter hkStep hkSmall
  have hIter_pos : 0 < iterateDenRatio k := lt_of_le_of_ne (norm_nonneg _) hkIter.symm
  have hStep_pos : 0 < ‖d k‖ := lt_of_le_of_ne (norm_nonneg _) hkStep.symm
  have hCurrentLower := hLower hkK (stepErr k)
  have hStepLower :
      η * sqpStepErrorRatio x d h1231.xStar k ≤ ‖currentPair k‖ / iterateDenRatio k := by
    -- Divide the packed lower bound by the iterate denominator to expose the step ratio.
    rw [sqpStepErrorRatio]
    change η * (‖stepErr k‖ / iterateDenRatio k) ≤ ‖currentPair k‖ / iterateDenRatio k
    calc
      η * (‖stepErr k‖ / iterateDenRatio k) =
          (η * ‖stepErr k‖) / iterateDenRatio k := by
            rw [mul_div_assoc]
      _ ≤ ‖currentPair k‖ / iterateDenRatio k := by
            exact div_le_div_of_nonneg_right hCurrentLower hIter_pos.le
  have hCurrentTriangle :
      ‖currentPair k‖ / iterateDenRatio k ≤
        ‖projectedErrorPair k‖ / iterateDenRatio k + remainderRatio k := by
    -- Compare the current packed pair to the projected-error pair through the packed remainder.
    have hNormCurrent :
        ‖currentPair k‖ ≤ ‖projectedErrorPair k‖ + ‖currentPair k - projectedErrorPair k‖ := by
      calc
        ‖currentPair k‖ = ‖projectedErrorPair k + (currentPair k - projectedErrorPair k)‖ := by
          abel_nf
        _ ≤ ‖projectedErrorPair k‖ + ‖currentPair k - projectedErrorPair k‖ := by
              exact norm_add_le _ _
    calc
      ‖currentPair k‖ / iterateDenRatio k ≤
          (‖projectedErrorPair k‖ + ‖currentPair k - projectedErrorPair k‖) / iterateDenRatio k := by
            exact div_le_div_of_nonneg_right hNormCurrent hIter_pos.le
      _ = ‖projectedErrorPair k‖ / iterateDenRatio k + remainderRatio k := by
            simp [remainderRatio, add_div]
  have hStepTriangleRatio :
      ‖d k‖ / iterateDenRatio k ≤ 1 + sqpStepErrorRatio x d h1231.xStar k := by
    -- Rewrite `d_k = (x_k + d_k - x*) - (x_k - x*)` before dividing by `‖x_k - x*‖`.
    have hStepTriangle :
        ‖d k‖ ≤ iterateDenRatio k + ‖stepErr k‖ := by
      calc
        ‖d k‖ = ‖stepErr k - xErr k‖ := by
          congr 1
          dsimp [stepErr, xErr]
          abel
        _ ≤ ‖stepErr k‖ + ‖xErr k‖ := norm_sub_le _ _
        _ = iterateDenRatio k + ‖stepErr k‖ := by
              simp [iterateDenRatio, xErr, add_comm]
    calc
      ‖d k‖ / iterateDenRatio k ≤
          (iterateDenRatio k + ‖stepErr k‖) / iterateDenRatio k := by
            exact div_le_div_of_nonneg_right hStepTriangle hIter_pos.le
      _ = 1 + sqpStepErrorRatio x d h1231.xStar k := by
            rw [add_div, div_self hkIter]
            simp [iterateDenRatio, stepErr, xErr, sqpStepErrorRatio, add_comm, add_left_comm,
              add_assoc]
  have hHessianNonneg : 0 ≤ hessianRatio k := by
    -- Use the owner-level nonnegativity API for the displayed ratio instead of re-proving it
    -- ad hoc inside the final absorption argument.
    simpa [hessianRatio] using
      sqpProjectedHessianErrorRatio_nonneg
        (fun j ↦ problem.activeConstraintNullspaceProjection (x j) h1231.xStar)
        B
        (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
        d
        k
  have hProjectedOverIterate :
      ‖projectedErrorPair k‖ / iterateDenRatio k ≤
        hessianRatio k * (1 + sqpStepErrorRatio x d h1231.xStar k) := by
    -- Convert the projected packed first coordinate back to the displayed ratio `(12.3.12)`.
    have hPairRatio :
        hessianRatio k = ‖projectedErrorPair k‖ / ‖d k‖ := by
      dsimp [hessianRatio]
      rw [sqpProjectedHessianErrorRatio_apply,
        norm_projectedErrorPair_eq problem x d B h1231 k]
    have hEq :
        ‖projectedErrorPair k‖ / iterateDenRatio k =
          hessianRatio k * (‖d k‖ / iterateDenRatio k) := by
      rw [hPairRatio]
      field_simp [hkIter, hkStep]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hStepTriangleRatio hHessianNonneg
  have hStepUpperCore :
      η * sqpStepErrorRatio x d h1231.xStar k ≤
        hessianRatio k * (1 + sqpStepErrorRatio x d h1231.xStar k) + remainderRatio k := by
    exact hStepLower.trans <| hCurrentTriangle.trans <| add_le_add hProjectedOverIterate le_rfl
  have hAbsorb :
      (η / 2) * sqpStepErrorRatio x d h1231.xStar k ≤ hessianRatio k + remainderRatio k := by
    have hStepRatioNonneg : 0 ≤ sqpStepErrorRatio x d h1231.xStar k := by
      rw [sqpStepErrorRatio]
      positivity
    have hSmallMul :
        hessianRatio k * sqpStepErrorRatio x d h1231.xStar k ≤
          (η / 2) * sqpStepErrorRatio x d h1231.xStar k := by
      exact mul_le_mul_of_nonneg_right hkSmall hStepRatioNonneg
    nlinarith [hStepUpperCore, hSmallMul]
  have hη2_pos : 0 < η / 2 := by positivity
  calc
    sqpStepErrorRatio x d h1231.xStar k =
        ((η / 2) * sqpStepErrorRatio x d h1231.xStar k) / (η / 2) := by
          field_simp [hη2_pos.ne']
    _ ≤ (hessianRatio k + remainderRatio k) / (η / 2) := by
          exact div_le_div_of_nonneg_right hAbsorb hη2_pos.le
    _ = (2 / η) * (hessianRatio k + remainderRatio k) := by
          field_simp [hη2_pos.ne']

/-- Helper for Chapter12 Theorem 12.3.3: core imported proof of the theorem-surface equivalence
between superlinear SQP steps and the projected Hessian-model error ratio. The public theorem
stays in the target file as a thin wrapper over this support theorem so the heavy elaboration
burden lives in item-local support code. -/
theorem iff_projectedHessianErrorRatio_tendsto_zero_core
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedHessianErrorRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0) :
    HasSuperlinearlyConvergentStep x d h1231.xStar ↔
      Tendsto
        (sqpProjectedHessianErrorRatio
          (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          B
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
          d)
        atTop
        (nhds (0 : ℝ)) := by
  constructor
  · intro hStep
    exact
      projectedHessianErrorRatio_tendsto_zero_of_superlinearStep
        problem x d B h1231 hBselfAdjoint hAssumption1232
        hStepRatioDenominator_ne hProjectedHessianErrorRatioDenominator_ne hStep
  · intro hHessian
    exact
      superlinearStep_of_projectedHessianErrorRatio_tendsto_zero
        problem x d B h1231 hBselfAdjoint hAssumption1232
        hStepRatioDenominator_ne hProjectedHessianErrorRatioDenominator_ne hHessian

end HasSuperlinearlyConvergentStep

end Chapter12Theorem1233
