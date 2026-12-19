/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_13
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter08.Corollary_8_2_9
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_13
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_11
import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_3_3
import SunYuanOptimizationTheoryMethods.Chapter08.Lemma_8_2_4
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1.Subproblem
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1.Optimality
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Order.IntermediateValue

open Matrix

noncomputable section

public section

variable {m n : ℕ}

/-- Helper for Chapter13 Theorem 13.5.1: the smooth Chapter 8 bridge replaces the two norm
constraints by the squared inequalities `‖d‖^2 ≤ Δ^2` and
`‖c + Aᵀ d‖^2 ≤ ξ^2` on the coordinate model `Fin n → ℝ`. -/
def cdtSquaredFeasibleSet
    (Δ ξ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) : Set (Fin n → ℝ) :=
  {x | ‖WithLp.toLp 2 x‖ ^ 2 ≤ Δ ^ 2 ∧
      ‖cdtConstraintResidual c A (WithLp.toLp 2 x)‖ ^ 2 ≤ ξ ^ 2}

/-- Helper for Chapter13 Theorem 13.5.1: once `Δ` and `ξ` are nonnegative, the squared bridge
feasible set has exactly the original CDT feasible set after transporting points with
`WithLp.toLp 2`. -/
theorem mem_cdtSquaredFeasibleSet_iff
    {A : JacobianMatrix n m} {c : ConstraintVector m} {Δ ξ : ℝ}
    (hΔ : 0 ≤ Δ) (hξ : 0 ≤ ξ) (x : Fin n → ℝ) :
    x ∈ cdtSquaredFeasibleSet Δ ξ c A ↔ WithLp.toLp 2 x ∈ cdtFeasibleSet Δ ξ c A := by
  constructor
  · intro hx
    rcases hx with ⟨hTrustSq, hResidualSq⟩
    have hTrust : ‖WithLp.toLp 2 x‖ ≤ Δ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 x), hΔ, hTrustSq]
    have hResidual : ‖cdtConstraintResidual c A (WithLp.toLp 2 x)‖ ≤ ξ := by
      nlinarith [norm_nonneg (cdtConstraintResidual c A (WithLp.toLp 2 x)), hξ, hResidualSq]
    simpa [mem_cdtFeasibleSet_iff] using And.intro hTrust hResidual
  · intro hx
    rcases (mem_cdtFeasibleSet_iff Δ ξ c A (WithLp.toLp 2 x)).1 hx with ⟨hTrust, hResidual⟩
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg (WithLp.toLp 2 x), hΔ, hTrust]
    · nlinarith [norm_nonneg (cdtConstraintResidual c A (WithLp.toLp 2 x)), hξ, hResidual]

/-- Helper for Chapter13 Theorem 13.5.1: a CDT global minimizer remains a global minimizer for
the squared feasible-set bridge after transporting the comparison points through `WithLp.toLp 2`.
-/
theorem cdtSquaredIsMinOn_of_isCdtSolution
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n}
    (hΔ : 0 ≤ Δ) (hξ : 0 ≤ ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar) :
    IsMinOn
      (fun x : Fin n → ℝ ↦ cdtObjective B g (WithLp.toLp 2 x))
      (cdtSquaredFeasibleSet Δ ξ c A)
      dStar.ofLp := by
  -- Transport feasible comparison points from the squared bridge back to the original CDT
  -- feasible set, then reuse the original global-minimum owner.
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧ IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  rw [isMinOn_iff]
  intro x hx
  have hxCdt : WithLp.toLp 2 x ∈ cdtFeasibleSet Δ ξ c A :=
    (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ) hΔ hξ x).1 hx
  have hMin := (isMinOn_iff.mp hSolutionData.2) (WithLp.toLp 2 x) hxCdt
  have hdStar : WithLp.toLp 2 dStar.ofLp = dStar := WithLp.toLp_ofLp 2 dStar
  simpa [hdStar] using hMin

/-- Helper for Chapter13 Theorem 13.5.1: the squared smooth bridge is packaged as the canonical
Chapter 8 standard constrained optimization owner with two inequality constraints. -/
def cdtSquaredProblem
    (B : MatrixN n) (g : StepVector n) (A : JacobianMatrix n m) (c : ConstraintVector m)
    (Δ ξ : ℝ) : StandardConstrainedOptimizationProblem n 2 where
  eqCount := 0
  eqCount_le := Nat.zero_le 2
  objective := fun x ↦ cdtObjective B g (WithLp.toLp 2 x)
  constraint := fun i x ↦
    if i = 0 then
      Δ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2
    else
      ξ ^ 2 - ‖cdtConstraintResidual c A (WithLp.toLp 2 x)‖ ^ 2

/-- Helper for Chapter13 Theorem 13.5.1: forgetting the contiguous inequality indexing of the
squared bridge gives the Chapter 8 constrained optimization owner used by the KKT API. -/
abbrev cdtSquaredConstrainedProblem
    (B : MatrixN n) (g : StepVector n) (A : JacobianMatrix n m) (c : ConstraintVector m)
    (Δ ξ : ℝ) :
    ConstrainedOptimizationProblem n 2
      (cdtSquaredProblem B g A c Δ ξ).eqIndices
      (cdtSquaredProblem B g A c Δ ξ).ineqIndices :=
  (cdtSquaredProblem B g A c Δ ξ).toConstrainedOptimizationProblem

/-- Helper for Chapter13 Theorem 13.5.1: the first squared bridge constraint is the trust-region
inequality `Δ^2 - ‖d‖^2`. -/
@[simp] theorem cdtSquaredProblem_constraint_zero
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x : Fin n → ℝ) :
    (cdtSquaredProblem B g A c Δ ξ).constraint 0 x =
      Δ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2 := by
  -- The leading squared owner constraint is definitionally the trust-region inequality.
  simp [cdtSquaredProblem]

/-- Helper for Chapter13 Theorem 13.5.1: the second squared bridge constraint is the residual
inequality `ξ^2 - ‖c + Aᵀ d‖^2`. -/
@[simp] theorem cdtSquaredProblem_constraint_one
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x : Fin n → ℝ) :
    (cdtSquaredProblem B g A c Δ ξ).constraint 1 x =
      ξ ^ 2 - ‖cdtConstraintResidual c A (WithLp.toLp 2 x)‖ ^ 2 := by
  -- The trailing squared owner constraint is definitionally the residual inequality.
  simp [cdtSquaredProblem]

/-- Helper for Chapter13 Theorem 13.5.1: feasibility for the Chapter 8 squared owner is exactly
membership in `cdtSquaredFeasibleSet Δ ξ c A`. -/
@[simp] theorem mem_cdtSquaredProblem_iff
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x : Fin n → ℝ) :
    x ∈ cdtSquaredProblem B g A c Δ ξ ↔ x ∈ cdtSquaredFeasibleSet Δ ξ c A := by
  -- Unfold the standard owner feasibility clauses and rewrite the two `Fin 2` inequalities.
  change x ∈ (cdtSquaredProblem B g A c Δ ξ).feasibleSet ↔ x ∈ cdtSquaredFeasibleSet Δ ξ c A
  rw [StandardConstrainedOptimizationProblem.mem_feasibleSet_iff]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have h0 :
        0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 x := by
          exact hx.2 0 (by simp [StandardConstrainedOptimizationProblem.ineqIndices, cdtSquaredProblem])
      simpa [cdtSquaredFeasibleSet] using h0
    · have h1 :
        0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 x := by
          exact hx.2 1 (by simp [StandardConstrainedOptimizationProblem.ineqIndices, cdtSquaredProblem])
      simpa [cdtSquaredFeasibleSet] using h1
  · intro hx
    constructor
    · intro i hi
      simp [StandardConstrainedOptimizationProblem.eqIndices, cdtSquaredProblem] at hi
    · intro i hi
      fin_cases i
      · simpa [cdtSquaredFeasibleSet] using hx.1
      · simpa [cdtSquaredFeasibleSet] using hx.2

/-- Helper for Chapter13 Theorem 13.5.1: the squared bridge objective is differentiable at every
point because it is the Euclidean quadratic objective with Hessian `B` and linear term `g`. -/
theorem cdtSquaredConstrainedProblem_objectiveDifferentiableAt
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (hB : B.IsSymm) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (cdtSquaredConstrainedProblem B g A c Δ ξ).objective x := by
  -- Rewrite the Euclidean transport of the squared owner objective to the standard quadratic
  -- owner pointwise, then reuse the Chapter 4 quadratic-gradient API.
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hEuclidean :
      DifferentiableAt ℝ problem.euclideanObjective (WithLp.toLp 2 x) := by
    change DifferentiableAt ℝ (fun y : StepVector n ↦ cdtObjective B g y) (WithLp.toLp 2 x)
    have hObjEq : (fun y : StepVector n ↦ cdtObjective B g y) = quadraticObjective B g 0 := by
      funext y
      simp [cdtObjective, quadraticObjective, dotProduct, PiLp.inner_apply, mul_comm,
        add_comm, add_left_comm, add_assoc]
    rw [hObjEq]
    exact (hasGradientAt_quadraticObjective B g 0 hB (WithLp.toLp 2 x)).differentiableAt
  exact (problem.differentiableAt_euclideanObjective_iff x).1 hEuclidean

/-- Helper for Chapter13 Theorem 13.5.1: both squared bridge constraints are differentiable at
every point, so the Chapter 8 KKT owner has the required first-order smoothness data. -/
theorem cdtSquaredConstrainedProblem_hasConstraintGradientsAt
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x : Fin n → ℝ) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).HasConstraintGradientsAt x := by
  -- Each squared constraint is the difference of a constant and a norm-square of an affine map.
  intro i
  fin_cases i
  · have hEuclidean :
        DifferentiableAt ℝ
          ((cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanConstraint 0)
          (WithLp.toLp 2 x) := by
      change DifferentiableAt ℝ
        (fun y : StepVector n ↦ Δ ^ 2 - ‖y‖ ^ (2 : ℕ))
        (WithLp.toLp 2 x)
      exact
        ((show HasFDerivAt (fun y : StepVector n ↦ y)
            (ContinuousLinearMap.id ℝ (StepVector n))
            (WithLp.toLp 2 x) from hasFDerivAt_id (WithLp.toLp 2 x)).norm_sq).differentiableAt.const_sub
          (Δ ^ 2)
    exact
      ((cdtSquaredConstrainedProblem B g A c Δ ξ).differentiableAt_euclideanConstraint_iff 0 x).1
        hEuclidean
  · have hAffine :
        HasFDerivAt
          (fun y : StepVector n ↦ c + Matrix.toEuclideanLin A.transpose y)
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose))
          (WithLp.toLp 2 x) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)).hasFDerivAt.const_add c)
    have hEuclidean :
        DifferentiableAt ℝ
          ((cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanConstraint 1)
          (WithLp.toLp 2 x) := by
      change DifferentiableAt ℝ
        (fun y : StepVector n ↦ ξ ^ 2 - ‖c + Matrix.toEuclideanLin A.transpose y‖ ^ (2 : ℕ))
        (WithLp.toLp 2 x)
      exact hAffine.norm_sq.differentiableAt.const_sub (ξ ^ 2)
    exact
      ((cdtSquaredConstrainedProblem B g A c Δ ξ).differentiableAt_euclideanConstraint_iff 1 x).1
        hEuclidean

/-- Helper for Chapter13 Theorem 13.5.1: a global minimizer on the squared feasible bridge is in
particular a local minimizer for the Chapter 8 squared owner. -/
theorem cdtSquaredIsLocalMinOn_of_isCdtSolution
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n}
    (hΔ : 0 ≤ Δ) (hξ : 0 ≤ ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar) :
    IsLocalMinOn
      (cdtSquaredConstrainedProblem B g A c Δ ξ).objective
      (cdtSquaredConstrainedProblem B g A c Δ ξ).feasibleSet
      dStar.ofLp := by
  -- The squared bridge already packages the CDT global minimum as an `IsMinOn` statement.
  have hSquaredMinOn :
      IsMinOn
        (fun x : Fin n → ℝ ↦ cdtObjective B g (WithLp.toLp 2 x))
        (cdtSquaredFeasibleSet Δ ξ c A)
        dStar.ofLp :=
    cdtSquaredIsMinOn_of_isCdtSolution
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hΔ hξ hSolution
  -- A global minimum on the feasible set is automatically a local minimum on that same set.
  change {x : Fin n → ℝ |
      (cdtSquaredConstrainedProblem B g A c Δ ξ).objective dStar.ofLp ≤
        (cdtSquaredConstrainedProblem B g A c Δ ξ).objective x} ∈
    nhdsWithin dStar.ofLp (cdtSquaredConstrainedProblem B g A c Δ ξ).feasibleSet
  refine Filter.mem_of_superset self_mem_nhdsWithin ?_
  intro x hx
  have hxSquared :
      x ∈ cdtSquaredFeasibleSet Δ ξ c A :=
    (mem_cdtSquaredProblem_iff (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) x).1 hx
  exact (isMinOn_iff.mp hSquaredMinOn) x hxSquared

/-- Helper for Chapter13 Theorem 13.5.1: the source assumption `cdtXiMin Δ c A < ξ` provides a
strictly feasible point for the squared Chapter 8 bridge. When the trust-region witness happens
to lie on the boundary `‖d‖ = Δ`, shrink it slightly along its own ray and use continuity of the
residual norm to preserve strict residual feasibility. -/
theorem existsStrictlyFeasibleCdtSquaredPoint
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ}
    (hΔ : 0 < Δ) (hXi : cdtXiMin Δ c A < ξ) :
    ∃ xInt : Fin n → ℝ,
      0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt ∧
      0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt := by
  have hValuesNonempty : (cdtResidualNormValues Δ c A).Nonempty := by
    refine ⟨‖c‖, ?_⟩
    refine ⟨0, ?_, ?_⟩
    · simpa using hΔ.le
    · simp [cdtConstraintResidual]
  have hInf : sInf (cdtResidualNormValues Δ c A) < ξ := by
    simpa [cdtXiMin] using hXi
  rcases exists_lt_of_csInf_lt hValuesNonempty hInf with ⟨r, hr, hrlt⟩
  rcases hr with ⟨d0, hd0Trust, hd0Eq⟩
  have hResidualLt : ‖cdtConstraintResidual c A d0‖ < ξ := by
    rw [hd0Eq]
    exact hrlt
  by_cases hTrustStrict : ‖d0‖ < Δ
  · refine ⟨d0.ofLp, ?_, ?_⟩
    · -- The witness already lies strictly inside the trust region.
      simpa [cdtSquaredProblem_constraint_zero, WithLp.toLp_ofLp 2 d0] using
        sub_pos.mpr (show ‖d0‖ ^ 2 < Δ ^ 2 by
          nlinarith [norm_nonneg d0, hΔ, hTrustStrict])
    · -- Its residual norm is already strictly below `ξ`.
      simpa [cdtSquaredProblem_constraint_one, WithLp.toLp_ofLp 2 d0] using
        sub_pos.mpr (show ‖cdtConstraintResidual c A d0‖ ^ 2 < ξ ^ 2 by
          nlinarith [norm_nonneg (cdtConstraintResidual c A d0), hResidualLt])
  · have hNormEq : ‖d0‖ = Δ := le_antisymm hd0Trust (le_of_not_gt hTrustStrict)
    have hd0_ne : d0 ≠ 0 := by
      intro hd0_zero
      have : ‖d0‖ < Δ := by simpa [hd0_zero] using hΔ
      exact hTrustStrict this
    let φ : ℝ → ℝ := fun t ↦ ‖cdtConstraintResidual c A (t • d0)‖
    have hφ_cont : Continuous φ := by
      have hres' :
          Continuous fun t : ℝ ↦ c + t • Matrix.toEuclideanLin A.transpose d0 := by
        exact
          continuous_const.add
            (continuous_id.smul
              (continuous_const : Continuous fun _ : ℝ ↦ Matrix.toEuclideanLin A.transpose d0))
      have hres :
          Continuous fun t : ℝ ↦ cdtConstraintResidual c A (t • d0) := by
        simpa [cdtConstraintResidual, LinearMap.map_smul] using hres'
      exact hres.norm
    have hφ_one : φ 1 < ξ := by
      simpa [φ] using hResidualLt
    have hEventually : {t : ℝ | φ t < ξ} ∈ nhds (1 : ℝ) := by
      exact (isOpen_lt hφ_cont continuous_const).mem_nhds hφ_one
    rcases Metric.mem_nhds_iff.mp hEventually with ⟨ε, hεpos, hεball⟩
    let ε' : ℝ := min ε 1
    let t : ℝ := 1 - ε' / 2
    have hε'pos : 0 < ε' := by
      exact lt_min hεpos zero_lt_one
    have htPos : 0 < t := by
      have hε'le : ε' ≤ 1 := min_le_right _ _
      dsimp [t]
      nlinarith
    have htLt : t < 1 := by
      dsimp [t]
      nlinarith
    have htBall : t ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hdist : |t - 1| = ε' / 2 := by
        have hle : ε' / 2 ≤ 1 := by
          have : ε' ≤ 1 := min_le_right _ _
          nlinarith
        have hnonpos : t - 1 ≤ 0 := by
          dsimp [t]
          nlinarith
        rw [abs_of_nonpos hnonpos]
        dsimp [t]
        ring
      rw [hdist]
      have hε'ltε : ε' / 2 < ε := by
        have hε'le : ε' ≤ ε := min_le_left _ _
        nlinarith
      exact hε'ltε
    have hResidualScaled : ‖cdtConstraintResidual c A (t • d0)‖ < ξ := by
      exact hεball htBall
    have hTrustScaled : ‖t • d0‖ < Δ := by
      rw [norm_smul, Real.norm_of_nonneg htPos.le, hNormEq]
      nlinarith
    refine ⟨(t • d0).ofLp, ?_, ?_⟩
    · -- Shrinking the boundary witness makes the trust-region inequality strict.
      simpa [cdtSquaredProblem_constraint_zero, WithLp.toLp_ofLp 2 (t • d0)] using
        sub_pos.mpr (show ‖t • d0‖ ^ 2 < Δ ^ 2 by
          nlinarith [norm_nonneg (t • d0), hΔ, hTrustScaled])
    · -- The residual norm remains strictly below `ξ` after the small radial shrink.
      simpa [cdtSquaredProblem_constraint_one, WithLp.toLp_ofLp 2 (t • d0)] using
        sub_pos.mpr (show ‖cdtConstraintResidual c A (t • d0)‖ ^ 2 < ξ ^ 2 by
          nlinarith [norm_nonneg (cdtConstraintResidual c A (t • d0)), hResidualScaled])

/-- Helper for Chapter13 Theorem 13.5.1: once the squared owner's linearized-descent set is
empty, the already imported Chapter 8 Farkas/KKT packaging produces a KKT multiplier without
importing the unavailable `Theorem_8_2_16` artifact. -/
theorem existsIsKKTPoint_of_emptyLinearizedDescentSystemLocal
    {E I : Set (Fin m)}
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasConstraintGradientsAt xStar)
    (h_empty_linearized :
      problem.linearizedFeasibleDirectionSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
        (∅ : Set (Fin n → ℝ))) :
    ∃ lamStar : Fin m → ℝ, problem.IsKKTPoint xStar lamStar := by
  classical
  let xStarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xStar
  let gradC : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ gradient (problem.euclideanConstraint i) xStarE
  have hobjectiveE : DifferentiableAt ℝ problem.euclideanObjective xStarE := by
    -- Transport the objective differentiability hypothesis to the Euclidean model used by the
    -- Chapter 8 multiplier lemma.
    exact (problem.differentiableAt_euclideanObjective_iff xStar).2 h_objective
  have hdisjEqActive :
      Disjoint problem.eqIndices (problem.activeIneqIndexSet xStar) := by
    rw [Set.disjoint_left]
    intro i hi_eq hi_active
    exact
      Set.disjoint_left.mp
          (by
            simpa [ConstrainedOptimizationProblem.eqIndices,
              ConstrainedOptimizationProblem.ineqIndices]
              using problem.eqIndices_disjoint_ineqIndices)
          hi_eq ((problem.mem_activeIneqIndexSet_iff xStar i).1 hi_active).1
  have hdisjEqIneq :
      Disjoint problem.eqIndices problem.ineqIndices := by
    simpa [ConstrainedOptimizationProblem.eqIndices, ConstrainedOptimizationProblem.ineqIndices]
      using problem.eqIndices_disjoint_ineqIndices
  have hEmpty :
      descentDirections problem.euclideanObjective xStarE ∩
          {u |
            (∀ i ∈ problem.eqIndices, inner ℝ u (gradC i) = 0) ∧
              ∀ i ∈ problem.activeIneqIndexSet xStar, 0 ≤ inner ℝ u (gradC i)} =
        (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
    -- Rewrite the linearized-descent emptiness statement into the Euclidean gradient system
    -- expected by the imported Farkas lemma.
    simpa [xStarE, gradC] using
      problem.euclidean_linearized_descent_system_eq_empty_of_linearizedDescentDirections_eq_empty
        xStar hxStar h_constraints h_empty_linearized
  obtain ⟨lam, hlam_nonneg, hgrad_repr⟩ :=
    (descentDirections_inter_constraintGradientSystem_eq_empty_iff_exists_multiplier
      (X := EuclideanSpace ℝ (Fin n)) (ι := Fin m)
      problem.eqIndices (problem.activeIneqIndexSet xStar) hdisjEqActive
      problem.euclideanObjective xStarE (gradient problem.euclideanObjective xStarE) gradC
      hobjectiveE.hasGradientAt).1 hEmpty
  let lamStar : Fin m → ℝ :=
    fun i ↦ if i ∈ problem.activeConstraintIndexSet xStar then lam i else 0
  have hgrad_repr_full :
      gradient problem.euclideanObjective xStarE = ∑ i : Fin m, lamStar i • gradC i := by
    -- Zero-extend the active-set multiplier returned by Farkas to the full `Fin m` owner.
    let _ : Fintype ↑problem.eqIndices := Fintype.ofFinite ↑problem.eqIndices
    let _ : Fintype ↑(problem.activeIneqIndexSet xStar) :=
      Fintype.ofFinite ↑(problem.activeIneqIndexSet xStar)
    have heq_sum :
        (∑ i : problem.eqIndices, lam i • gradC i) =
          Finset.sum (Finset.univ.filter fun i : Fin m => i ∈ problem.eqIndices)
            (fun i ↦ lam i • gradC i) := by
      calc
        (∑ i : problem.eqIndices, lam i • gradC i)
            = Finset.sum
                ((Finset.univ : Finset problem.eqIndices).map
                  (Function.Embedding.subtype (fun i : Fin m => i ∈ problem.eqIndices)))
                (fun i ↦ lam i • gradC i) := by
                  simp [Finset.sum_map]
        _ = Finset.sum (Finset.univ.filter fun i : Fin m => i ∈ problem.eqIndices)
              (fun i ↦ lam i • gradC i) := by
                rw [Finset.univ_map_subtype]
    have hactive_sum :
        (∑ i : problem.activeIneqIndexSet xStar, lam i • gradC i) =
          Finset.sum (Finset.univ.filter fun i : Fin m => i ∈ problem.activeIneqIndexSet xStar)
            (fun i ↦ lam i • gradC i) := by
      calc
        (∑ i : problem.activeIneqIndexSet xStar, lam i • gradC i)
            = Finset.sum
                ((Finset.univ : Finset (problem.activeIneqIndexSet xStar)).map
                  (Function.Embedding.subtype
                    (fun i : Fin m => i ∈ problem.activeIneqIndexSet xStar)))
                (fun i ↦ lam i • gradC i) := by
                  simp [Finset.sum_map]
        _ = Finset.sum (Finset.univ.filter fun i : Fin m => i ∈ problem.activeIneqIndexSet xStar)
              (fun i ↦ lam i • gradC i) := by
                rw [Finset.univ_map_subtype]
    have hzero_extend :
        ∑ i : Fin m, (if i ∈ problem.activeConstraintIndexSet xStar then lam i else 0) • gradC i =
          (∑ i : Fin m, if i ∈ problem.eqIndices then lam i • gradC i else 0) +
            ∑ i : Fin m,
              if i ∈ problem.activeIneqIndexSet xStar then lam i • gradC i else 0 :=
      ConstrainedOptimizationProblem.zero_extended_active_constraint_multiplier_sum_eq_eq_add_active
        (problem := problem) (xStar := xStar) (lam := lam) (V := EuclideanSpace ℝ (Fin n)) gradC
    calc
      gradient problem.euclideanObjective xStarE
          = (∑ i : problem.eqIndices, lam i • gradC i) +
              ∑ i : problem.activeIneqIndexSet xStar, lam i • gradC i := hgrad_repr
      _ = Finset.sum (Finset.univ.filter fun i : Fin m => i ∈ problem.eqIndices)
            (fun i ↦ lam i • gradC i) +
          Finset.sum (Finset.univ.filter fun i : Fin m => i ∈ problem.activeIneqIndexSet xStar)
            (fun i ↦ lam i • gradC i) := by
            rw [heq_sum, hactive_sum]
      _ = (∑ i : Fin m, if i ∈ problem.eqIndices then lam i • gradC i else 0) +
            ∑ i : Fin m,
              if i ∈ problem.activeIneqIndexSet xStar then lam i • gradC i else 0 := by
            simp [Finset.sum_filter]
      _ = ∑ i : Fin m, lamStar i • gradC i := by
            symm
            simpa [lamStar] using hzero_extend
  have hnot_activeConstraint_of_not_activeIneq :
      ∀ ⦃i : Fin m⦄, i ∈ problem.ineqIndices →
        i ∉ problem.activeIneqIndexSet xStar →
          i ∉ problem.activeConstraintIndexSet xStar := by
    intro i hi_ineq hi_not_active hi_constraint
    rw [problem.activeConstraintIndexSet_def] at hi_constraint
    rcases hi_constraint with hi_eq | hi_active
    · exact Set.disjoint_left.mp hdisjEqIneq hi_eq hi_ineq
    · exact hi_not_active hi_active
  refine ⟨lamStar, ?_⟩
  refine
    { feasible := hxStar
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · intro i hi_ineq
    by_cases hi_active : i ∈ problem.activeIneqIndexSet xStar
    · have hi_constraint : i ∈ problem.activeConstraintIndexSet xStar := by
        rw [problem.activeConstraintIndexSet_def]
        exact Or.inr hi_active
      -- Active inequalities inherit the nonnegativity returned by the Farkas multiplier lemma.
      simpa [lamStar, hi_constraint] using hlam_nonneg i hi_active
    · have hi_not_constraint :
          i ∉ problem.activeConstraintIndexSet xStar :=
        hnot_activeConstraint_of_not_activeIneq hi_ineq hi_active
      -- Inactive inequalities receive the zero extension.
      simp [lamStar, hi_not_constraint]
  · -- The zero-extended multiplier exactly reproduces the objective gradient.
    rw [problem.gradient_euclideanLagrangian_eq_objective_sub_sum xStar lamStar
      h_objective h_constraints]
    rw [hgrad_repr_full]
    simp [gradC, xStarE]
  · intro i hi_ineq
    by_cases hi_active : i ∈ problem.activeIneqIndexSet xStar
    · have hi_constraint : i ∈ problem.activeConstraintIndexSet xStar := by
        rw [problem.activeConstraintIndexSet_def]
        exact Or.inr hi_active
      have hi_zero : problem.constraint i xStar = 0 :=
        (problem.mem_activeIneqIndexSet_iff xStar i).1 hi_active |>.2
      -- Active inequalities vanish at the feasible point, so complementary slackness is
      -- immediate.
      simp [lamStar, hi_constraint, hi_zero]
    · have hi_not_constraint :
          i ∉ problem.activeConstraintIndexSet xStar :=
        hnot_activeConstraint_of_not_activeIneq hi_ineq hi_active
      -- Inactive inequalities again carry multiplier `0`.
      simp [lamStar, hi_not_constraint]

/-- Helper for Chapter13 Theorem 13.5.1: the linearized pairing of the squared trust-region
constraint is the explicit source coefficient `-2⟪dStar, d⟫`. -/
theorem cdtSquaredConstraintZero_linearizedPairing
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x d : Fin n → ℝ) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 0 =
      -2 * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 d) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  rw [problem.linearizedConstraintPairing_eq_euclideanConstraint x d 0]
  change fderiv ℝ (fun y : StepVector n ↦ Δ ^ 2 - ‖y‖ ^ (2 : ℕ))
      (WithLp.toLp 2 x) (WithLp.toLp 2 d) =
    -2 * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 d)
  have hconst :
      HasGradientAt (fun _ : StepVector n ↦ Δ ^ 2) (0 : StepVector n) (WithLp.toLp 2 x) := by
    simpa using (hasGradientAt_const (c := Δ ^ 2) (x := WithLp.toLp 2 x))
  have hgrad :
      HasGradientAt (fun y : StepVector n ↦ Δ ^ 2 - ‖y‖ ^ (2 : ℕ))
        (-(2 : ℝ) • WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
    -- Rewrite the trust-region square as the `c = 2` instance of the generic
    -- `const - ‖·‖²` gradient formula.
    simpa [sub_eq_add_neg, two_smul, smul_smul, add_comm, add_left_comm, add_assoc] using
      (hasGradientAt_sub_half_mul_norm_sq (c := (2 : ℝ)) hconst)
  rw [hgrad.hasFDerivAt.fderiv]
  change inner ℝ (-(2 : ℝ) • WithLp.toLp 2 x) (WithLp.toLp 2 d) =
    -2 * inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 d)
  rw [real_inner_smul_left]

/-- Helper for Chapter13 Theorem 13.5.1: the linearized pairing of the squared residual
constraint is `-2⟪c + Aᵀx, Aᵀd⟫`, matching the source coefficient of the active residual norm.
-/
theorem cdtSquaredConstraintOne_linearizedPairing
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x d : Fin n → ℝ) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 1 =
      -2 * inner ℝ (cdtConstraintResidual c A (WithLp.toLp 2 x))
        (Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  rw [problem.linearizedConstraintPairing_eq_euclideanConstraint x d 1]
  change fderiv ℝ
      (fun y : StepVector n ↦ ξ ^ 2 - ‖c + Matrix.toEuclideanLin A.transpose y‖ ^ (2 : ℕ))
      (WithLp.toLp 2 x) (WithLp.toLp 2 d) =
    -2 * inner ℝ (cdtConstraintResidual c A (WithLp.toLp 2 x))
      (Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d))
  rw [fderiv_const_sub]
  have hAffine :
      HasFDerivAt
        (fun y : StepVector n ↦ c + Matrix.toEuclideanLin A.transpose y)
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose))
        (WithLp.toLp 2 x) := by
    -- The residual map is affine with linear part `Aᵀ`.
    simpa [add_comm, add_left_comm, add_assoc] using
      ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)).hasFDerivAt.const_add
        c)
  have hNormSq :
      fderiv ℝ
          (fun y : StepVector n ↦ ‖c + Matrix.toEuclideanLin A.transpose y‖ ^ (2 : ℕ))
          (WithLp.toLp 2 x) (WithLp.toLp 2 d) =
        2 * inner ℝ (cdtConstraintResidual c A (WithLp.toLp 2 x))
          (Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)) := by
    -- Evaluate the chain-rule derivative of the residual norm square on `d`.
    simpa [cdtConstraintResidual, inner_add_left, two_mul, add_assoc, add_left_comm, add_comm] using
      congrArg (fun f : StepVector n →L[ℝ] ℝ ↦ f (WithLp.toLp 2 d)) hAffine.norm_sq.fderiv
  rw [show (-fderiv ℝ
      (fun y : StepVector n ↦ ‖c + Matrix.toEuclideanLin A.transpose y‖ ^ (2 : ℕ))
      (WithLp.toLp 2 x)) (WithLp.toLp 2 d) =
      -((fderiv ℝ
        (fun y : StepVector n ↦ ‖c + Matrix.toEuclideanLin A.transpose y‖ ^ (2 : ℕ))
        (WithLp.toLp 2 x)) (WithLp.toLp 2 d)) by
      rfl]
  rw [hNormSq]
  ring

/-- Helper for Chapter13 Theorem 13.5.1: pairing the matrix action `A u` with `v` is the same as
pairing `u` with `Aᵀ v`. -/
theorem inner_toEuclideanLin_eq_inner_transpose
    (A : JacobianMatrix n m) (u : ConstraintVector m) (v : StepVector n) :
    inner ℝ (Matrix.toEuclideanLin A u) v =
      inner ℝ u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both inner products to the same finite matrix sum.
  simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter13 Theorem 13.5.1: if the squared trust-region constraint is active at
`xStar` but strict at `xInt`, then the direction from `xStar` to `xInt` has positive
linearized pairing with that active constraint. -/
theorem cdtSquaredConstraintZero_pairing_pos_of_active_of_strictFeasible
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {xStar xInt : Fin n → ℝ}
    (hActive :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 xStar = 0)
    (hStrict :
      0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt) :
    0 < (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing xStar
      (xInt - xStar) 0 := by
  let s : StepVector n := WithLp.toLp 2 (xInt - xStar)
  have hxInt_eq :
      WithLp.toLp 2 xInt = WithLp.toLp 2 xStar + s := by
    simp [s]
  have hExpand0 :=
    norm_add_sq_real (WithLp.toLp 2 xStar) s
  have hExpand :
      ‖WithLp.toLp 2 xInt‖ ^ (2 : ℕ) =
        ‖WithLp.toLp 2 xStar‖ ^ (2 : ℕ) +
          2 * inner ℝ (WithLp.toLp 2 xStar) s + ‖s‖ ^ (2 : ℕ) := by
    rw [hxInt_eq]
    simpa [add_comm, add_left_comm, add_assoc] using hExpand0
  have hPairing :
      0 < -2 * inner ℝ (WithLp.toLp 2 xStar) s := by
    -- Compare the active boundary value at `xStar` with the strict interior value at `xInt`.
    rw [cdtSquaredProblem_constraint_zero] at hActive hStrict
    nlinarith [hActive, hStrict, hExpand, sq_nonneg ‖s‖]
  rw [cdtSquaredConstraintZero_linearizedPairing]
  simpa [s] using hPairing

/-- Helper for Chapter13 Theorem 13.5.1: if the squared residual constraint is active at
`xStar` but strict at `xInt`, then the direction from `xStar` to `xInt` has positive
linearized pairing with that active constraint. -/
theorem cdtSquaredConstraintOne_pairing_pos_of_active_of_strictFeasible
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {xStar xInt : Fin n → ℝ}
    (hActive :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 xStar = 0)
    (hStrict :
      0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt) :
    0 < (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing xStar
      (xInt - xStar) 1 := by
  let rStar : ConstraintVector m := cdtConstraintResidual c A (WithLp.toLp 2 xStar)
  let s : ConstraintVector m :=
    Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 (xInt - xStar))
  have hs_eq :
      s =
        Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 xInt) -
          Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 xStar) := by
    ext i
    simp [s, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, sub_eq_add_neg,
      Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc]
  have hxInt_eq :
      cdtConstraintResidual c A (WithLp.toLp 2 xInt) = rStar + s := by
    ext i
    simp [rStar, cdtConstraintResidual, hs_eq, add_assoc]
  have hExpand0 := norm_add_sq_real rStar s
  have hExpand :
      ‖cdtConstraintResidual c A (WithLp.toLp 2 xInt)‖ ^ (2 : ℕ) =
        ‖rStar‖ ^ (2 : ℕ) + 2 * inner ℝ rStar s + ‖s‖ ^ (2 : ℕ) := by
    rw [hxInt_eq]
    simpa [add_comm, add_left_comm, add_assoc] using hExpand0
  have hPairing : 0 < -2 * inner ℝ rStar s := by
    -- Compare the active boundary value at `xStar` with the strict interior value at `xInt`.
    rw [cdtSquaredProblem_constraint_one] at hActive hStrict
    nlinarith [hActive, hStrict, hExpand, sq_nonneg ‖s‖]
  rw [cdtSquaredConstraintOne_linearizedPairing]
  change 0 < -2 * inner ℝ rStar s
  exact hPairing

/-- Helper for Chapter13 Theorem 13.5.1: the squared trust-region constraint has gradient
`-2 • dStar` at the CDT point `dStar`. -/
theorem cdtSquaredConstraintZero_gradient
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (dStar : StepVector n) :
    gradient
        ((cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanConstraint 0)
        dStar =
      -(2 : ℝ) • dStar := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  -- Identify the Euclidean gradient by testing it against arbitrary directions.
  apply ext_inner_left ℝ
  intro y
  calc
    inner ℝ y (gradient (problem.euclideanConstraint 0) dStar)
        = fderiv ℝ (problem.euclideanConstraint 0) dStar y := by
            simpa using
              (inner_gradient_right (𝕜 := ℝ) (f := problem.euclideanConstraint 0)
                (x := y) (y := dStar)).symm
    _ = problem.linearizedConstraintPairing dStar.ofLp y.ofLp 0 := by
            simpa using
              (problem.linearizedConstraintPairing_eq_euclideanConstraint dStar.ofLp y.ofLp 0).symm
    _ = -2 * inner ℝ dStar y := by
            simpa [WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 y] using
              cdtSquaredConstraintZero_linearizedPairing
                (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp y.ofLp
    _ = inner ℝ y (-(2 : ℝ) • dStar) := by
            simpa [real_inner_comm] using
              (real_inner_smul_right y dStar (-2 : ℝ)).symm

/-- Helper for Chapter13 Theorem 13.5.1: the squared residual constraint has gradient
`-2 • A (c + Aᵀ dStar)` at the CDT point `dStar`. -/
theorem cdtSquaredConstraintOne_gradient
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (dStar : StepVector n) :
    gradient
        ((cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanConstraint 1)
        dStar =
      -(2 : ℝ) • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  -- Reduce the gradient claim to the explicit linearized-pairing formula.
  apply ext_inner_left ℝ
  intro y
  calc
    inner ℝ y (gradient (problem.euclideanConstraint 1) dStar)
        = fderiv ℝ (problem.euclideanConstraint 1) dStar y := by
            simpa using
              (inner_gradient_right (𝕜 := ℝ) (f := problem.euclideanConstraint 1)
                (x := y) (y := dStar)).symm
    _ = problem.linearizedConstraintPairing dStar.ofLp y.ofLp 1 := by
            simpa using
              (problem.linearizedConstraintPairing_eq_euclideanConstraint dStar.ofLp y.ofLp 1).symm
    _ = -2 *
          inner ℝ (cdtConstraintResidual c A dStar)
            (Matrix.toEuclideanLin A.transpose y) := by
            simpa [WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 y] using
              cdtSquaredConstraintOne_linearizedPairing
                (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp y.ofLp
    _ = -2 * inner ℝ y (Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) := by
            have hAdj :=
              _root_.inner_toEuclideanLin_eq_inner_transpose A (cdtConstraintResidual c A dStar) y
            rw [real_inner_comm] at hAdj
            nlinarith [hAdj]
    _ = inner ℝ y (-(2 : ℝ) • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) := by
            simpa using
              (real_inner_smul_right y (Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar))
                (-2 : ℝ)).symm

/-- Helper for Chapter13 Theorem 13.5.1: along the ray `x + t • d`, the squared trust-region
constraint equals its value at `x` plus the linearized pairing term and the negative quadratic
remainder `-t^2 ‖d‖^2`. -/
theorem cdtSquaredConstraintZero_ray_eq
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x d : Fin n → ℝ) (t : ℝ) :
    (cdtSquaredProblem B g A c Δ ξ).constraint 0 (x + t • d) =
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 x +
        t * (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 0 -
          t ^ (2 : ℕ) * ‖WithLp.toLp 2 d‖ ^ (2 : ℕ) := by
  let u : StepVector n := WithLp.toLp 2 x
  let v : StepVector n := WithLp.toLp 2 d
  -- Expand the squared norm of the affine ray in the Euclidean model.
  have hRay :
      WithLp.toLp 2 (x + t • d) = u + t • v := by
    simp [u, v]
  have hExpand0 := norm_add_sq_real u (t • v)
  have hExpand :
      ‖WithLp.toLp 2 (x + t • d)‖ ^ (2 : ℕ) =
        ‖u‖ ^ (2 : ℕ) + 2 * inner ℝ u (t • v) + ‖t • v‖ ^ (2 : ℕ) := by
    rw [hRay]
    simpa [u, v] using hExpand0
  have hInner : inner ℝ u (t • v) = t * inner ℝ u v := by
    rw [real_inner_smul_right]
  have hNormSmul : ‖t • v‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖v‖ ^ (2 : ℕ) := by
    rw [norm_smul]
    calc
      (‖t‖ * ‖v‖) ^ (2 : ℕ) = ‖t‖ ^ (2 : ℕ) * ‖v‖ ^ (2 : ℕ) := by ring
      _ = t ^ (2 : ℕ) * ‖v‖ ^ (2 : ℕ) := by
          rw [Real.norm_eq_abs, sq_abs]
  have hPair :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 0 =
        -2 * inner ℝ u v := by
    simpa [u, v] using
      cdtSquaredConstraintZero_linearizedPairing
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) x d
  -- Substitute the explicit linearized term and the quadratic remainder into the ray expansion.
  rw [cdtSquaredProblem_constraint_zero, cdtSquaredProblem_constraint_zero, hPair]
  nlinarith [hExpand, hInner, hNormSmul]

/-- Helper for Chapter13 Theorem 13.5.1: along the ray `x + t • d`, the squared residual
constraint equals its value at `x` plus the linearized pairing term and the negative quadratic
remainder coming from `Aᵀ d`. -/
theorem cdtSquaredConstraintOne_ray_eq
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x d : Fin n → ℝ) (t : ℝ) :
    (cdtSquaredProblem B g A c Δ ξ).constraint 1 (x + t • d) =
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 x +
        t * (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 1 -
          t ^ (2 : ℕ) *
            ‖Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)‖ ^ (2 : ℕ) := by
  let r : ConstraintVector m := cdtConstraintResidual c A (WithLp.toLp 2 x)
  let s : ConstraintVector m := Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)
  -- Expand the residual ray `r + t • s` and isolate the linearized pairing coefficient.
  have hResidualRay :
      cdtConstraintResidual c A (WithLp.toLp 2 (x + t • d)) = r + t • s := by
    simp [r, s, cdtConstraintResidual, add_assoc, add_left_comm, add_comm]
  have hExpand0 := norm_add_sq_real r (t • s)
  have hExpand :
      ‖cdtConstraintResidual c A (WithLp.toLp 2 (x + t • d))‖ ^ (2 : ℕ) =
        ‖r‖ ^ (2 : ℕ) + 2 * inner ℝ r (t • s) + ‖t • s‖ ^ (2 : ℕ) := by
    rw [hResidualRay]
    simpa [r, s] using hExpand0
  have hInner : inner ℝ r (t • s) = t * inner ℝ r s := by
    rw [real_inner_smul_right]
  have hNormSmul : ‖t • s‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ) := by
    rw [norm_smul]
    calc
      (‖t‖ * ‖s‖) ^ (2 : ℕ) = ‖t‖ ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ) := by ring
      _ = t ^ (2 : ℕ) * ‖s‖ ^ (2 : ℕ) := by
          rw [Real.norm_eq_abs, sq_abs]
  have hPair :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 1 =
        -2 * inner ℝ r s := by
    simpa [r, s] using
      cdtSquaredConstraintOne_linearizedPairing
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) x d
  -- The ray identity is the norm-square expansion rewritten through the residual pairing.
  rw [cdtSquaredProblem_constraint_one, cdtSquaredProblem_constraint_one, hPair]
  nlinarith [hExpand, hInner, hNormSmul]

/-- Helper for Chapter13 Theorem 13.5.1: a positive linear term dominates a nonnegative
quadratic term on a short interval `[0, δ]`. -/
theorem nonneg_on_Icc_of_pos_linear_sub_quadratic
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, 0 ≤ t * a - t ^ (2 : ℕ) * b := by
  refine ⟨a / (b + 1), by positivity, ?_⟩
  intro t ht
  have hb1_pos : 0 < b + 1 := by linarith
  have ht_nonneg : 0 ≤ t := ht.1
  have htb1 : t * (b + 1) ≤ a := by
    have hmul :
        t * (b + 1) ≤ (a / (b + 1)) * (b + 1) :=
      mul_le_mul_of_nonneg_right ht.2 hb1_pos.le
    have hdiv : (a / (b + 1)) * (b + 1) = a := by
      field_simp [hb1_pos.ne']
    rwa [hdiv] at hmul
  have htb : t * b ≤ a := by
    nlinarith
  -- Multiply the linear bound by the nonnegative parameter `t`.
  nlinarith

/-- Helper for Chapter13 Theorem 13.5.1: an active squared trust-region constraint with positive
linearized pairing stays nonnegative on a short feasible ray. -/
theorem cdtSquaredConstraintZero_nonneg_on_small_segment_of_active_pairing_pos
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {x d : Fin n → ℝ}
    (hActive : (cdtSquaredProblem B g A c Δ ξ).constraint 0 x = 0)
    (hPairPos :
      0 < (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 0) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (x + t • d) := by
  have hQuad : 0 ≤ ‖WithLp.toLp 2 d‖ ^ (2 : ℕ) := sq_nonneg ‖WithLp.toLp 2 d‖
  rcases
      nonneg_on_Icc_of_pos_linear_sub_quadratic
        (a := (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 0)
        (b := ‖WithLp.toLp 2 d‖ ^ (2 : ℕ)) hPairPos hQuad with
    ⟨δ, hδ, hInterval⟩
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  -- Rewrite the active constraint along the ray and keep only the dominated positive term.
  rw [cdtSquaredConstraintZero_ray_eq, hActive]
  simpa using hInterval t ht

/-- Helper for Chapter13 Theorem 13.5.1: an active squared residual constraint with positive
linearized pairing stays nonnegative on a short feasible ray. -/
theorem cdtSquaredConstraintOne_nonneg_on_small_segment_of_active_pairing_pos
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {x d : Fin n → ℝ}
    (hActive : (cdtSquaredProblem B g A c Δ ξ).constraint 1 x = 0)
    (hPairPos :
      0 < (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 1) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (x + t • d) := by
  have hQuad :
      0 ≤ ‖Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)‖ ^ (2 : ℕ) := by
    exact sq_nonneg ‖Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)‖
  rcases
      nonneg_on_Icc_of_pos_linear_sub_quadratic
        (a := (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing x d 1)
        (b := ‖Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 d)‖ ^ (2 : ℕ))
        hPairPos hQuad with
    ⟨δ, hδ, hInterval⟩
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  -- The active residual constraint is handled by the same short-interval domination argument.
  rw [cdtSquaredConstraintOne_ray_eq, hActive]
  simpa using hInterval t ht

/-- Helper for Chapter13 Theorem 13.5.1: the squared bridge objective has Euclidean gradient
`B dStar + g` at the CDT point `dStar`. -/
theorem cdtSquaredObjective_gradient
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (hB : B.IsSymm) (dStar : StepVector n) :
    gradient ((cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanObjective) dStar =
      Matrix.toEuclideanLin B dStar + g := by
  -- Rewrite the transported objective to the Chapter 4 quadratic owner and read off its
  -- Euclidean gradient.
  change gradient (fun y : StepVector n ↦ cdtObjective B g y) dStar =
    Matrix.toEuclideanLin B dStar + g
  have hObjEq : (fun y : StepVector n ↦ cdtObjective B g y) = quadraticObjective B g 0 := by
    funext y
    simp [cdtObjective, quadraticObjective, dotProduct, PiLp.inner_apply, mul_comm,
      add_comm, add_left_comm, add_assoc]
  rw [hObjEq]
  exact gradient_quadraticObjective B g 0 hB dStar

/-- Helper for Chapter13 Theorem 13.5.1: a squared-owner KKT multiplier produces the source CDT
multiplier pair after multiplying the two squared multipliers by `2`. -/
theorem cdtOptimalityPair_of_squaredKKTPoint
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n}
    (hB : B.IsSymm) (hΔ : 0 ≤ Δ) (hξ : 0 ≤ ξ)
    (hObjective :
      DifferentiableAt ℝ (cdtSquaredConstrainedProblem B g A c Δ ξ).objective dStar.ofLp)
    (hConstraints :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).HasConstraintGradientsAt dStar.ofLp)
    {lam : Fin 2 → ℝ}
    (hKKT : (cdtSquaredConstrainedProblem B g A c Δ ξ).IsKKTPoint dStar.ofLp lam) :
    IsCdtOptimalityPair B g A c Δ ξ dStar (2 * lam 0) (2 * lam 1) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hZeroIneq : (0 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
    simp [cdtSquaredProblem]
  have hOneIneq : (1 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (1 : Fin 2).1
    simp [cdtSquaredProblem]
  have hStationary0 :
      Matrix.toEuclideanLin B dStar + g +
        (2 * lam 0) • dStar +
        (2 * lam 1) • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = 0 := by
    have hStationary := hKKT.stationarity
    -- Rewrite the Euclidean KKT stationarity equation into the CDT gradients.
    rw [problem.gradient_euclideanLagrangian_eq_objective_sub_sum dStar.ofLp lam
      hObjective hConstraints] at hStationary
    rw [Fin.sum_univ_two] at hStationary
    rw [cdtSquaredObjective_gradient (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      hB dStar] at hStationary
    rw [cdtSquaredConstraintZero_gradient (B := B) (g := g) (A := A) (c := c) (Δ := Δ)
      (ξ := ξ) dStar] at hStationary
    rw [cdtSquaredConstraintOne_gradient (B := B) (g := g) (A := A) (c := c) (Δ := Δ)
      (ξ := ξ) dStar] at hStationary
    simpa [problem, WithLp.toLp_ofLp 2 dStar, sub_eq_add_neg, add_assoc, add_left_comm,
      add_comm, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hStationary
  have hResidualImage :
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) =
        Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
    -- Expand the affine residual map through the linear action of `A`.
    calc
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)
          = Matrix.toEuclideanLin A (c + Matrix.toEuclideanLin A.transpose dStar) := by
              rfl
      _ = Matrix.toEuclideanLin A c +
            Matrix.toEuclideanLin A (Matrix.toEuclideanLin A.transpose dStar) := by
              rw [map_add]
      _ = Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
              ext i
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  refine
    { lambda_nonneg := by
        have hLam := hKKT.dualFeasible 0 hZeroIneq
        nlinarith
      mu_nonneg := by
        have hMu := hKKT.dualFeasible 1 hOneIneq
        nlinarith
      stationarity := ?_
      trustRegionComplementarity := ?_
      residualComplementarity := ?_ }
  · have hStationary1 :
        Matrix.toEuclideanLin B dStar + g +
          (2 * lam 0) • dStar +
          (2 * lam 1) • Matrix.toEuclideanLin A c +
          (2 * lam 1) • Matrix.toEuclideanLin (A * A.transpose) dStar = 0 := by
      -- Replace the residual image by the affine split `A c + A Aᵀ dStar`.
      have hStationary := hStationary0
      rw [hResidualImage, smul_add] at hStationary
      abel_nf at hStationary ⊢
      exact hStationary
    have hShiftedApply :
        Matrix.toEuclideanLin (cdtShiftedHessian B A (2 * lam 0) (2 * lam 1)) dStar =
          Matrix.toEuclideanLin B dStar +
            (2 * lam 0) • dStar +
            (2 * lam 1) • Matrix.toEuclideanLin (A * A.transpose) dStar := by
      -- Expand the shifted Hessian action once, then keep the rest of the proof in that normal
      -- form to avoid repeated transport through matrix definitions.
      change
        WithLp.toLp 2 ((cdtShiftedHessian B A (2 * lam 0) (2 * lam 1)).mulVec dStar.ofLp) =
          WithLp.toLp 2 (B.mulVec dStar.ofLp) +
            (2 * lam 0) • dStar +
            (2 * lam 1) • WithLp.toLp 2 ((A * A.transpose).mulVec dStar.ofLp)
      simp [cdtShiftedHessian, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, add_assoc, add_left_comm,
        add_comm]
      abel_nf
    have hStationary2 :
        Matrix.toEuclideanLin (cdtShiftedHessian B A (2 * lam 0) (2 * lam 1)) dStar +
          (g + (2 * lam 1) • Matrix.toEuclideanLin A c) = 0 := by
      -- Rewrite the shifted-Hessian term to the explicit additive form already identified above.
      rw [hShiftedApply]
      have hStationary := hStationary1
      abel_nf at hStationary ⊢
      exact hStationary
    exact (eq_neg_iff_add_eq_zero).2 hStationary2
  · have hComp0 := hKKT.complementarySlackness 0 hZeroIneq
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hComp0 with hLam0 | hConstraint0
    · simp [hLam0]
    · change (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 at hConstraint0
      rw [cdtSquaredProblem_constraint_zero] at hConstraint0
      have hNormEq : ‖dStar‖ = Δ := by
        nlinarith [hConstraint0, hΔ, norm_nonneg dStar]
      rw [hNormEq]
      ring
  · have hComp1 := hKKT.complementarySlackness 1 hOneIneq
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hComp1 with hLam1 | hConstraint1
    · simp [hLam1]
    · change (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 at hConstraint1
      rw [cdtSquaredProblem_constraint_one] at hConstraint1
      have hResidualEq : ‖cdtConstraintResidual c A dStar‖ = ξ := by
        nlinarith [hConstraint1, hξ, norm_nonneg (cdtConstraintResidual c A dStar)]
      rw [hResidualEq]
      ring

/-- Helper for Chapter13 Theorem 13.5.1: a source CDT optimality pair transports back to the
Chapter 8 squared owner as the multiplier vector `![lambdaStar / 2, muStar / 2]`. -/
theorem cdtSquaredKKTPoint_of_cdtOptimalityPair
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).IsKKTPoint
      dStar.ofLp ![lambdaStar / 2, muStar / 2] := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧ IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hΔ : 0 ≤ Δ := by
    exact le_trans (norm_nonneg dStar) ((mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1).1
  have hξ : 0 ≤ ξ := by
    exact le_trans
      (norm_nonneg (cdtConstraintResidual c A dStar))
      ((mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1).2
  have hObjective :
      DifferentiableAt ℝ problem.objective dStar.ofLp :=
    cdtSquaredConstrainedProblem_objectiveDifferentiableAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hB dStar.ofLp
  have hConstraints :
      problem.HasConstraintGradientsAt dStar.ofLp :=
    cdtSquaredConstrainedProblem_hasConstraintGradientsAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp
  have hZeroIneq : (0 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
    simp [cdtSquaredProblem]
  have hOneIneq : (1 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (1 : Fin 2).1
    simp [cdtSquaredProblem]
  have hFeasible : dStar.ofLp ∈ problem := by
    -- Reuse the already verified squared-feasible-set bridge to recover KKT feasibility.
    change dStar.ofLp ∈ (cdtSquaredProblem B g A c Δ ξ).feasibleSet
    exact
      (mem_cdtSquaredProblem_iff (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp).2 <|
        (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ) hΔ hξ dStar.ofLp).2
          hSolutionData.1
  have hResidualImage :
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) =
        Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
    -- Expand the residual image once so the stationarity algebra stays in a single normal form.
    calc
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)
          = Matrix.toEuclideanLin A (c + Matrix.toEuclideanLin A.transpose dStar) := by
              rfl
      _ = Matrix.toEuclideanLin A c +
            Matrix.toEuclideanLin A (Matrix.toEuclideanLin A.transpose dStar) := by
              rw [map_add]
      _ = Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
              ext i
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hShiftedApply :
      Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) dStar =
        Matrix.toEuclideanLin B dStar +
          lambdaStar • dStar +
          muStar • Matrix.toEuclideanLin (A * A.transpose) dStar := by
    -- Expand the shifted Hessian action once before comparing it with the source stationarity
    -- identity.
    change
      WithLp.toLp 2 ((cdtShiftedHessian B A lambdaStar muStar).mulVec dStar.ofLp) =
        WithLp.toLp 2 (B.mulVec dStar.ofLp) +
          lambdaStar • dStar +
          muStar • WithLp.toLp 2 ((A * A.transpose).mulVec dStar.ofLp)
    simp [cdtShiftedHessian, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, add_assoc, add_left_comm,
      add_comm]
    abel_nf
  have hStationary0 :
      Matrix.toEuclideanLin B dStar + g +
        lambdaStar • dStar +
        muStar • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = 0 := by
    -- Rewrite the source stationarity equation into the same `B d + g + λ d + μ A r = 0`
    -- normal form used by the squared-owner gradient formula.
    have hStationary1 :
        Matrix.toEuclideanLin B dStar + g +
          lambdaStar • dStar +
          muStar • Matrix.toEuclideanLin A c +
          muStar • Matrix.toEuclideanLin (A * A.transpose) dStar = 0 := by
      have hStationary := hOptimality.stationarity
      rw [hShiftedApply] at hStationary
      have hStationary' := (eq_neg_iff_add_eq_zero).1 hStationary
      abel_nf at hStationary' ⊢
      exact hStationary'
    rw [hResidualImage, smul_add]
    have hStationary2 := hStationary1
    abel_nf at hStationary2 ⊢
    exact hStationary2
  refine
    { feasible := hFeasible
      dualFeasible := ?_
      stationarity := ?_
      complementarySlackness := ?_ }
  · intro i hi
    fin_cases i
    · simpa using (show 0 ≤ lambdaStar / 2 from by nlinarith [hOptimality.lambda_nonneg])
    · simpa using (show 0 ≤ muStar / 2 from by nlinarith [hOptimality.mu_nonneg])
  · -- Match the squared-owner stationarity gradient with the already normalized source identity.
    rw [problem.gradient_euclideanLagrangian_eq_objective_sub_sum dStar.ofLp
      ![lambdaStar / 2, muStar / 2] hObjective hConstraints]
    rw [Fin.sum_univ_two]
    rw [cdtSquaredObjective_gradient (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      hB dStar]
    rw [cdtSquaredConstraintZero_gradient (B := B) (g := g) (A := A) (c := c) (Δ := Δ)
      (ξ := ξ) dStar]
    rw [cdtSquaredConstraintOne_gradient (B := B) (g := g) (A := A) (c := c) (Δ := Δ)
      (ξ := ξ) dStar]
    have hHalfLambda : (2 : ℝ) * (lambdaStar / 2) = lambdaStar := by ring
    have hHalfMu : (2 : ℝ) * (muStar / 2) = muStar := by ring
    simpa [problem, WithLp.toLp_ofLp 2 dStar, sub_eq_add_neg, add_assoc, add_left_comm,
      add_comm, smul_smul, mul_assoc, mul_left_comm, mul_comm, hHalfLambda, hHalfMu] using
      hStationary0
  · intro i hi
    fin_cases i
    · -- Factor the squared trust-region constraint through `(Δ - ‖dStar‖)`.
      change (lambdaStar / 2) * (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0
      rw [cdtSquaredProblem_constraint_zero]
      have hHalfComp : (lambdaStar / 2) * (Δ - ‖dStar‖) = 0 := by
        nlinarith [hOptimality.trustRegionComplementarity]
      calc
        (lambdaStar / 2) * (Δ ^ 2 - ‖dStar‖ ^ 2)
            = ((lambdaStar / 2) * (Δ - ‖dStar‖)) * (Δ + ‖dStar‖) := by ring
        _ = 0 := by rw [hHalfComp, zero_mul]
    · -- The squared residual constraint factors through `(ξ - ‖c + Aᵀ dStar‖)`.
      change (muStar / 2) * (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0
      rw [cdtSquaredProblem_constraint_one]
      have hHalfComp : (muStar / 2) * (ξ - ‖cdtConstraintResidual c A dStar‖) = 0 := by
        nlinarith [hOptimality.residualComplementarity]
      calc
        (muStar / 2) *
            (ξ ^ 2 - ‖cdtConstraintResidual c A dStar‖ ^ 2)
            =
              ((muStar / 2) * (ξ - ‖cdtConstraintResidual c A dStar‖)) *
                (ξ + ‖cdtConstraintResidual c A dStar‖) := by ring
        _ = 0 := by rw [hHalfComp, zero_mul]

/-- Helper for Chapter13 Theorem 13.5.1: uniqueness of the source CDT optimality pair forces the
Chapter 8 squared owner's KKT multiplier to be unique as well. -/
theorem cdtSquaredKKTMultiplier_eq_of_uniqueOptimalityPair
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hUnique :
      ∀ {lambda mu},
        IsCdtOptimalityPair B g A c Δ ξ dStar lambda mu →
          lambda = lambdaStar ∧ mu = muStar)
    {lam : Fin 2 → ℝ}
    (hKKT : (cdtSquaredConstrainedProblem B g A c Δ ξ).IsKKTPoint dStar.ofLp lam) :
    lam = ![lambdaStar / 2, muStar / 2] := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧ IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hΔ : 0 ≤ Δ := by
    exact le_trans (norm_nonneg dStar) ((mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1).1
  have hξ : 0 ≤ ξ := by
    exact le_trans
      (norm_nonneg (cdtConstraintResidual c A dStar))
      ((mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1).2
  have hObjective :
      DifferentiableAt ℝ problem.objective dStar.ofLp :=
    cdtSquaredConstrainedProblem_objectiveDifferentiableAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hB dStar.ofLp
  have hConstraints :
      problem.HasConstraintGradientsAt dStar.ofLp :=
    cdtSquaredConstrainedProblem_hasConstraintGradientsAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp
  have hForward :
      IsCdtOptimalityPair B g A c Δ ξ dStar (2 * lam 0) (2 * lam 1) :=
    cdtOptimalityPair_of_squaredKKTPoint
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) (dStar := dStar)
      hB hΔ hξ hObjective hConstraints hKKT
  have hMatch := hUnique hForward
  -- Compare the two source multiplier pairs and divide the equalities by `2`.
  ext i
  fin_cases i
  · have hEntry : 2 * lam 0 = lambdaStar := hMatch.1
    simpa using (show lam 0 = lambdaStar / 2 from by linarith [hEntry])
  · have hEntry : 2 * lam 1 = muStar := hMatch.2
    simpa using (show lam 1 = muStar / 2 from by linarith [hEntry])

/-- Helper for Chapter13 Theorem 13.5.1: a strictly feasible squared-point witness pushes every
linearized feasible direction into the positive tangent cone, so the squared owner's
constraint qualification holds at the base point. -/
theorem cdtSquaredConstraintQualificationAt_of_strictFeasible
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {xStar xInt : Fin n → ℝ}
    (hxStar : xStar ∈ cdtSquaredConstrainedProblem B g A c Δ ξ)
    (hConstraints :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).HasConstraintGradientsAt xStar)
    (hStrict0 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt)
    (hStrict1 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).ConstraintQualificationAt xStar := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  rw [problem.constraintQualificationAt_iff]
  ext d
  constructor
  · intro hdTangent
    -- The forward inclusion is the existing Chapter 8 differentiability bridge from tangent
    -- directions to linearized feasible directions.
    exact
      hasConstraintGradients_subset_linearizedFeasibleDirectionSet
        problem xStar hxStar hConstraints hdTangent
  · intro hdLinearized
    have hZeroIneq : (0 : Fin 2) ∈ problem.ineqIndices := by
      change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
      simp [cdtSquaredProblem]
    have hOneIneq : (1 : Fin 2) ∈ problem.ineqIndices := by
      change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (1 : Fin 2).1
      simp [cdtSquaredProblem]
    have hActiveIneq_of_activeConstraint :
        ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
          i ∈ problem.activeIneqIndexSet xStar := by
      intro i hi
      rcases (problem.mem_activeConstraintIndexSet_iff xStar i).1 hi with hi_eq | hi_ineq
      · exfalso
        change i.1 < (cdtSquaredProblem B g A c Δ ξ).eqCount at hi_eq
        simp [cdtSquaredProblem] at hi_eq
      · exact (problem.mem_activeIneqIndexSet_iff xStar i).2 hi_ineq
    have hActiveConstraintEqZero :
        ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
          problem.constraint i xStar = 0 := by
      intro i hi
      exact
        (problem.mem_activeIneqIndexSet_iff xStar i).1 (hActiveIneq_of_activeConstraint hi) |>.2
    have hPairingAddSmul :
        ∀ (i : Fin 2) (u w : Fin n → ℝ) (a : ℝ),
          problem.linearizedConstraintPairing xStar (u + a • w) i =
            problem.linearizedConstraintPairing xStar u i +
              a * problem.linearizedConstraintPairing xStar w i := by
      intro i u w a
      rw [problem.linearizedConstraintPairing_eq]
      simp [mul_comm, mul_left_comm, mul_assoc]
    let v : Fin n → ℝ := xInt - xStar
    have hInteriorPairingPos :
        ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
          0 < problem.linearizedConstraintPairing xStar v i := by
      intro i hi
      fin_cases i
      · have hZero : problem.constraint 0 xStar = 0 := hActiveConstraintEqZero hi
        change (cdtSquaredProblem B g A c Δ ξ).constraint 0 xStar = 0 at hZero
        simpa [problem, v] using
          cdtSquaredConstraintZero_pairing_pos_of_active_of_strictFeasible
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (xStar := xStar) (xInt := xInt) hZero hStrict0
      · have hZero : problem.constraint 1 xStar = 0 := hActiveConstraintEqZero hi
        change (cdtSquaredProblem B g A c Δ ξ).constraint 1 xStar = 0 at hZero
        simpa [problem, v] using
          cdtSquaredConstraintOne_pairing_pos_of_active_of_strictFeasible
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (xStar := xStar) (xInt := xInt) hZero hStrict1
    rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit xStar d).1 hdLinearized with
      ⟨_, hActiveGrad, _, hActiveIneq⟩
    have hActivePairingNonneg :
        ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
          0 ≤ problem.linearizedConstraintPairing xStar d i := by
      intro i hi
      exact hActiveIneq i (hActiveIneq_of_activeConstraint hi)
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let dSeq : ℕ → Fin n → ℝ := fun k ↦ d + ε k • v
    -- The strict interior direction turns every linearized feasible direction into a genuinely
    -- feasible perturbed ray.
    have hPosTangent : d ∈ posTangentConeAt problem.feasibleSet xStar := by
      classical
      let hSeg0 : ∀ k : ℕ,
          ∃ δ0 > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ0,
            0 ≤ problem.constraint 0 (xStar + t • dSeq k) := by
        intro k
        by_cases hActive0 : (0 : Fin 2) ∈ problem.activeConstraintIndexSet xStar
        · have hPair0Pos :
              0 < problem.linearizedConstraintPairing xStar (dSeq k) 0 := by
            rw [hPairingAddSmul 0 d v (ε k)]
            have hEpsPos : 0 < ε k := by
              positivity
            nlinarith [hActivePairingNonneg hActive0, hInteriorPairingPos hActive0, hEpsPos]
          have hZero : problem.constraint 0 xStar = 0 := hActiveConstraintEqZero hActive0
          change (cdtSquaredProblem B g A c Δ ξ).constraint 0 xStar = 0 at hZero
          rcases
              cdtSquaredConstraintZero_nonneg_on_small_segment_of_active_pairing_pos
                (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
                (x := xStar) (d := dSeq k) hZero hPair0Pos with
            ⟨δ, hδ, hδprop⟩
          refine ⟨δ, hδ, ?_⟩
          intro t ht
          change 0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (xStar + t • dSeq k)
          exact hδprop t ht
        · simpa [problem, dSeq] using
            problem.inactiveIneq_nonneg_on_small_segment
              xStar (dSeq k) hxStar hConstraints hZeroIneq hActive0
      let hSeg1 : ∀ k : ℕ,
          ∃ δ1 > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ1,
            0 ≤ problem.constraint 1 (xStar + t • dSeq k) := by
        intro k
        by_cases hActive1 : (1 : Fin 2) ∈ problem.activeConstraintIndexSet xStar
        · have hPair1Pos :
              0 < problem.linearizedConstraintPairing xStar (dSeq k) 1 := by
            rw [hPairingAddSmul 1 d v (ε k)]
            have hEpsPos : 0 < ε k := by
              positivity
            nlinarith [hActivePairingNonneg hActive1, hInteriorPairingPos hActive1, hEpsPos]
          have hZero : problem.constraint 1 xStar = 0 := hActiveConstraintEqZero hActive1
          change (cdtSquaredProblem B g A c Δ ξ).constraint 1 xStar = 0 at hZero
          rcases
              cdtSquaredConstraintOne_nonneg_on_small_segment_of_active_pairing_pos
                (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
                (x := xStar) (d := dSeq k) hZero hPair1Pos with
            ⟨δ, hδ, hδprop⟩
          refine ⟨δ, hδ, ?_⟩
          intro t ht
          change 0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (xStar + t • dSeq k)
          exact hδprop t ht
        · simpa [problem, dSeq] using
            problem.inactiveIneq_nonneg_on_small_segment
              xStar (dSeq k) hxStar hConstraints hOneIneq hActive1
      let δ0 : ℕ → ℝ := fun k ↦ Classical.choose (hSeg0 k)
      let δ1 : ℕ → ℝ := fun k ↦ Classical.choose (hSeg1 k)
      let delta : ℕ → ℝ := fun k ↦ min (ε k) (min (δ0 k) (δ1 k))
      have hDeltaPos : ∀ k, 0 < delta k := by
        intro k
        have hEpsPos : 0 < ε k := by positivity
        have hδ0Pos : 0 < δ0 k := (Classical.choose_spec (hSeg0 k)).1
        have hδ1Pos : 0 < δ1 k := (Classical.choose_spec (hSeg1 k)).1
        exact lt_min hEpsPos (lt_min hδ0Pos hδ1Pos)
      have hFeasibleSeq : ∀ k, xStar + delta k • dSeq k ∈ problem.feasibleSet := by
        intro k
        have hDeltaMem0 : delta k ∈ Set.Icc (0 : ℝ) (δ0 k) := by
          exact ⟨(hDeltaPos k).le, le_trans (min_le_right _ _) (min_le_left _ _)⟩
        have hDeltaMem1 : delta k ∈ Set.Icc (0 : ℝ) (δ1 k) := by
          exact ⟨(hDeltaPos k).le, le_trans (min_le_right _ _) (min_le_right _ _)⟩
        have hConstraint0 :
            0 ≤ problem.constraint 0 (xStar + delta k • dSeq k) :=
          (Classical.choose_spec (hSeg0 k)).2 (delta k) hDeltaMem0
        have hConstraint1 :
            0 ≤ problem.constraint 1 (xStar + delta k • dSeq k) :=
          (Classical.choose_spec (hSeg1 k)).2 (delta k) hDeltaMem1
        change xStar + delta k • dSeq k ∈ cdtSquaredProblem B g A c Δ ξ
        rw [mem_cdtSquaredProblem_iff]
        refine ⟨?_, ?_⟩
        · have hTrust :
              0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (xStar + delta k • dSeq k) := by
            change 0 ≤ problem.constraint 0 (xStar + delta k • dSeq k)
            exact hConstraint0
          rw [cdtSquaredProblem_constraint_zero] at hTrust
          nlinarith
        · have hResidual :
              0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (xStar + delta k • dSeq k) := by
            change 0 ≤ problem.constraint 1 (xStar + delta k • dSeq k)
            exact hConstraint1
          rw [cdtSquaredProblem_constraint_one] at hResidual
          nlinarith
      have hDSeq :
          Filter.Tendsto dSeq Filter.atTop (nhds d) := by
        have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hSmul :
            Filter.Tendsto (fun k ↦ ε k • v) Filter.atTop (nhds ((0 : ℝ) • v)) := by
          exact hEps.smul tendsto_const_nhds
        simpa [dSeq, zero_smul] using (tendsto_const_nhds.add hSmul)
      have hDelta :
          Filter.Tendsto delta Filter.atTop (nhds (0 : ℝ)) := by
        have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine squeeze_zero (fun k ↦ (hDeltaPos k).le) ?_ hEps
        intro k
        exact min_le_left _ _
      exact (mem_posTangentConeAt_iff_exists_seq_pos).2
        ⟨dSeq, delta, hDeltaPos, hFeasibleSeq, hDSeq, hDelta⟩
    exact hPosTangent

/-- Helper for Chapter13 Theorem 13.5.1: a strictly feasible squared-point witness pushes every
strict linearized-descent direction into the positive tangent cone, so the squared owner's
linearized-descent system is empty at a local minimizer. -/
theorem cdtSquaredLinearizedDescentDirections_eq_empty_of_strictFeasible
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {xStar xInt : Fin n → ℝ}
    (hxStar : xStar ∈ cdtSquaredConstrainedProblem B g A c Δ ξ)
    (hObjective :
      DifferentiableAt ℝ (cdtSquaredConstrainedProblem B g A c Δ ξ).objective xStar)
    (hConstraints :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).HasConstraintGradientsAt xStar)
    (hLocalMin :
      IsLocalMinOn
        (cdtSquaredConstrainedProblem B g A c Δ ξ).objective
        (cdtSquaredConstrainedProblem B g A c Δ ξ).feasibleSet
        xStar)
    (hStrict0 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt)
    (hStrict1 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedFeasibleDirectionSet xStar ∩
        ((WithLp.toLp 2) ⁻¹'
          descentDirections
            (cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanObjective
            (WithLp.toLp 2 xStar)) =
      (∅ : Set (Fin n → ℝ)) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let v : Fin n → ℝ := xInt - xStar
  have hZeroIneq : (0 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
    simp [cdtSquaredProblem]
  have hOneIneq : (1 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (1 : Fin 2).1
    simp [cdtSquaredProblem]
  have hActiveIneq_of_activeConstraint :
      ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
        i ∈ problem.activeIneqIndexSet xStar := by
    intro i hi
    rcases (problem.mem_activeConstraintIndexSet_iff xStar i).1 hi with hi_eq | hi_ineq
    · exfalso
      change i.1 < (cdtSquaredProblem B g A c Δ ξ).eqCount at hi_eq
      simp [cdtSquaredProblem] at hi_eq
    · exact (problem.mem_activeIneqIndexSet_iff xStar i).2 hi_ineq
  have hActiveConstraintEqZero :
      ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
        problem.constraint i xStar = 0 := by
    intro i hi
    exact (problem.mem_activeIneqIndexSet_iff xStar i).1 (hActiveIneq_of_activeConstraint hi) |>.2
  have hPairingAddSmul :
      ∀ (i : Fin 2) (u w : Fin n → ℝ) (a : ℝ),
        problem.linearizedConstraintPairing xStar (u + a • w) i =
          problem.linearizedConstraintPairing xStar u i +
            a * problem.linearizedConstraintPairing xStar w i := by
    intro i u w a
    rw [problem.linearizedConstraintPairing_eq]
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hInteriorPairingPos :
      ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
        0 < problem.linearizedConstraintPairing xStar v i := by
    intro i hi
    fin_cases i
    · have hZero : problem.constraint 0 xStar = 0 := hActiveConstraintEqZero hi
      change (cdtSquaredProblem B g A c Δ ξ).constraint 0 xStar = 0 at hZero
      simpa [problem, v] using
        cdtSquaredConstraintZero_pairing_pos_of_active_of_strictFeasible
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (xStar := xStar) (xInt := xInt) hZero hStrict0
    · have hZero : problem.constraint 1 xStar = 0 := hActiveConstraintEqZero hi
      change (cdtSquaredProblem B g A c Δ ξ).constraint 1 xStar = 0 at hZero
      simpa [problem, v] using
        cdtSquaredConstraintOne_pairing_pos_of_active_of_strictFeasible
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (xStar := xStar) (xInt := xInt) hZero hStrict1
  -- Every forbidden linearized descent direction would generate a tangent descent direction.
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  have hdLinearized : d ∈ problem.linearizedFeasibleDirectionSet xStar := hd.1
  have hdDescent :
      d ∈ ((WithLp.toLp 2) ⁻¹'
        descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) := hd.2
  rcases (problem.mem_linearizedFeasibleDirectionSet_iff_explicit xStar d).1 hdLinearized with
    ⟨_, hActiveGrad, _, hActiveIneq⟩
  have hActivePairingNonneg :
      ∀ {i : Fin 2}, i ∈ problem.activeConstraintIndexSet xStar →
        0 ≤ problem.linearizedConstraintPairing xStar d i := by
    intro i hi
    exact hActiveIneq i (hActiveIneq_of_activeConstraint hi)
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let dSeq : ℕ → Fin n → ℝ := fun k ↦ d + ε k • v
  have hPosTangent : d ∈ posTangentConeAt problem.feasibleSet xStar := by
    classical
    let hSeg0 : ∀ k : ℕ,
        ∃ δ0 > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ0,
          0 ≤ problem.constraint 0 (xStar + t • dSeq k) := by
      intro k
      by_cases hActive0 : (0 : Fin 2) ∈ problem.activeConstraintIndexSet xStar
      · have hPair0Pos :
            0 < problem.linearizedConstraintPairing xStar (dSeq k) 0 := by
          rw [hPairingAddSmul 0 d v (ε k)]
          have hEpsPos : 0 < ε k := by
            positivity
          nlinarith [hActivePairingNonneg hActive0, hInteriorPairingPos hActive0, hEpsPos]
        have hZero : problem.constraint 0 xStar = 0 := hActiveConstraintEqZero hActive0
        change (cdtSquaredProblem B g A c Δ ξ).constraint 0 xStar = 0 at hZero
        rcases
            cdtSquaredConstraintZero_nonneg_on_small_segment_of_active_pairing_pos
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (x := xStar) (d := dSeq k) hZero hPair0Pos with
          ⟨δ, hδ, hδprop⟩
        refine ⟨δ, hδ, ?_⟩
        intro t ht
        change 0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (xStar + t • dSeq k)
        exact hδprop t ht
      · simpa [problem, dSeq] using
          problem.inactiveIneq_nonneg_on_small_segment
            xStar (dSeq k) hxStar hConstraints hZeroIneq hActive0
    let hSeg1 : ∀ k : ℕ,
        ∃ δ1 > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ1,
          0 ≤ problem.constraint 1 (xStar + t • dSeq k) := by
      intro k
      by_cases hActive1 : (1 : Fin 2) ∈ problem.activeConstraintIndexSet xStar
      · have hPair1Pos :
            0 < problem.linearizedConstraintPairing xStar (dSeq k) 1 := by
          rw [hPairingAddSmul 1 d v (ε k)]
          have hEpsPos : 0 < ε k := by
            positivity
          nlinarith [hActivePairingNonneg hActive1, hInteriorPairingPos hActive1, hEpsPos]
        have hZero : problem.constraint 1 xStar = 0 := hActiveConstraintEqZero hActive1
        change (cdtSquaredProblem B g A c Δ ξ).constraint 1 xStar = 0 at hZero
        rcases
            cdtSquaredConstraintOne_nonneg_on_small_segment_of_active_pairing_pos
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (x := xStar) (d := dSeq k) hZero hPair1Pos with
          ⟨δ, hδ, hδprop⟩
        refine ⟨δ, hδ, ?_⟩
        intro t ht
        change 0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (xStar + t • dSeq k)
        exact hδprop t ht
      · simpa [problem, dSeq] using
          problem.inactiveIneq_nonneg_on_small_segment
            xStar (dSeq k) hxStar hConstraints hOneIneq hActive1
    let δ0 : ℕ → ℝ := fun k ↦ Classical.choose (hSeg0 k)
    let δ1 : ℕ → ℝ := fun k ↦ Classical.choose (hSeg1 k)
    let delta : ℕ → ℝ := fun k ↦ min (ε k) (min (δ0 k) (δ1 k))
    have hDeltaPos : ∀ k, 0 < delta k := by
      intro k
      have hEpsPos : 0 < ε k := by positivity
      have hδ0Pos : 0 < δ0 k := (Classical.choose_spec (hSeg0 k)).1
      have hδ1Pos : 0 < δ1 k := (Classical.choose_spec (hSeg1 k)).1
      exact lt_min hEpsPos (lt_min hδ0Pos hδ1Pos)
    have hFeasibleSeq : ∀ k, xStar + delta k • dSeq k ∈ problem.feasibleSet := by
      intro k
      have hDeltaMem0 : delta k ∈ Set.Icc (0 : ℝ) (δ0 k) := by
        exact ⟨(hDeltaPos k).le, le_trans (min_le_right _ _) (min_le_left _ _)⟩
      have hDeltaMem1 : delta k ∈ Set.Icc (0 : ℝ) (δ1 k) := by
        exact ⟨(hDeltaPos k).le, le_trans (min_le_right _ _) (min_le_right _ _)⟩
      have hConstraint0 :
          0 ≤ problem.constraint 0 (xStar + delta k • dSeq k) :=
        (Classical.choose_spec (hSeg0 k)).2 (delta k) hDeltaMem0
      have hConstraint1 :
          0 ≤ problem.constraint 1 (xStar + delta k • dSeq k) :=
        (Classical.choose_spec (hSeg1 k)).2 (delta k) hDeltaMem1
      change xStar + delta k • dSeq k ∈ cdtSquaredProblem B g A c Δ ξ
      rw [mem_cdtSquaredProblem_iff]
      refine ⟨?_, ?_⟩
      · have hTrust :
            0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (xStar + delta k • dSeq k) := by
          change 0 ≤ problem.constraint 0 (xStar + delta k • dSeq k)
          exact hConstraint0
        rw [cdtSquaredProblem_constraint_zero] at hTrust
        nlinarith
      · have hResidual :
            0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (xStar + delta k • dSeq k) := by
          change 0 ≤ problem.constraint 1 (xStar + delta k • dSeq k)
          exact hConstraint1
        rw [cdtSquaredProblem_constraint_one] at hResidual
        nlinarith
    have hDSeq :
        Filter.Tendsto dSeq Filter.atTop (nhds d) := by
      have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hSmul :
          Filter.Tendsto (fun k ↦ ε k • v) Filter.atTop (nhds ((0 : ℝ) • v)) := by
        exact hEps.smul tendsto_const_nhds
      simpa [dSeq, zero_smul] using (tendsto_const_nhds.add hSmul)
    have hDelta :
        Filter.Tendsto delta Filter.atTop (nhds (0 : ℝ)) := by
      have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun k ↦ (hDeltaPos k).le) ?_ hEps
      intro k
      exact min_le_left _ _
    -- The perturbed feasible rays converge back to `d`, so `d` lies in the tangent cone.
    exact (mem_posTangentConeAt_iff_exists_seq_pos).2
      ⟨dSeq, delta, hDeltaPos, hFeasibleSeq, hDSeq, hDelta⟩
  have hNoTangent :
      posTangentConeAt problem.feasibleSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
        (∅ : Set (Fin n → ℝ)) :=
    problem.tangent_descent_preimage_eq_empty_of_isLocalMinOn xStar hLocalMin hObjective
  have hdEmpty : d ∈ (∅ : Set (Fin n → ℝ)) := by
    have hdForbidden :
        d ∈ posTangentConeAt problem.feasibleSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) :=
      ⟨hPosTangent, hdDescent⟩
    simpa [hNoTangent] using hdForbidden
  simp at hdEmpty

/-- Chapter13 Theorem 13.5.1 (1): let `dStar` be a global solution of the CDT subproblem
`min cdtObjective B g d` on `cdtFeasibleSet Δ ξ c A`. Under the source assumption `(13.5.10)`,
represented here by the positive trust-region radius `0 < Δ` together with
`cdtXiMin Δ c A < ξ`, there exist nonnegative multipliers `lambdaStar` and `muStar` satisfying
the stationarity equation
`(B + lambdaStar I + muStar A Aᵀ) dStar = -(g + muStar A c)` and the complementarity relations
`lambdaStar * (Δ - ‖dStar‖) = 0` and
`muStar * (ξ - ‖cdtConstraintResidual c A dStar‖) = 0`. -/
theorem existsCdtOptimalityMultipliers
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} (hB : B.IsSymm)
    (hConstraintQualification : 0 < Δ ∧ cdtXiMin Δ c A < ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar) :
    ∃ lambdaStar muStar : ℝ, IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar := by
  -- Use the smooth squared bridge and Chapter 8 Fritz John multipliers, then rule out the
  -- abnormal branch with a strictly feasible point coming from `(13.5.10)`.
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧ IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hΔ : 0 ≤ Δ := le_of_lt hConstraintQualification.1
  have hξ : 0 ≤ ξ := by
    have hFeasible := hSolutionData.1
    exact le_trans
      (norm_nonneg (cdtConstraintResidual c A dStar))
      ((mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hFeasible).2
  have hSquaredMinOn :
      IsMinOn
        (fun x : Fin n → ℝ ↦ cdtObjective B g (WithLp.toLp 2 x))
        (cdtSquaredFeasibleSet Δ ξ c A)
        dStar.ofLp :=
    cdtSquaredIsMinOn_of_isCdtSolution
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hΔ hξ hSolution
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hxStar : dStar.ofLp ∈ problem := by
    -- The squared owner uses exactly the previously verified squared feasible set.
    change dStar.ofLp ∈ (cdtSquaredProblem B g A c Δ ξ).feasibleSet
    exact
      (mem_cdtSquaredProblem_iff (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp).2 <|
        (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ) hΔ hξ dStar.ofLp).2
          hSolutionData.1
  have hObjective :
      DifferentiableAt ℝ problem.objective dStar.ofLp :=
    cdtSquaredConstrainedProblem_objectiveDifferentiableAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hB dStar.ofLp
  have hConstraints :
      problem.HasConstraintGradientsAt dStar.ofLp :=
    cdtSquaredConstrainedProblem_hasConstraintGradientsAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp
  have hLocalMin :
      IsLocalMinOn problem.objective problem.feasibleSet dStar.ofLp :=
    cdtSquaredIsLocalMinOn_of_isCdtSolution
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hΔ hξ hSolution
  have hStrictFeasible :
      ∃ xInt : Fin n → ℝ,
        0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt ∧
        0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt :=
    existsStrictlyFeasibleCdtSquaredPoint
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      hConstraintQualification.1 hConstraintQualification.2
  rcases hStrictFeasible with ⟨xInt, hStrict0, hStrict1⟩
  have hEmptyLinearized :
      problem.linearizedFeasibleDirectionSet dStar.ofLp ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 dStar.ofLp)) =
        (∅ : Set (Fin n → ℝ)) :=
    cdtSquaredLinearizedDescentDirections_eq_empty_of_strictFeasible
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (xStar := dStar.ofLp) (xInt := xInt) hxStar hObjective hConstraints hLocalMin
      hStrict0 hStrict1
  obtain ⟨lam, hKKT⟩ :=
    existsIsKKTPoint_of_emptyLinearizedDescentSystemLocal
      problem dStar.ofLp hxStar hObjective hConstraints hEmptyLinearized
  refine ⟨2 * lam 0, 2 * lam 1, ?_⟩
  -- Convert the squared-owner KKT multiplier into the source multipliers `(λ*, μ*)`.
  exact cdtOptimalityPair_of_squaredKKTPoint
    (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) (dStar := dStar)
    hB hΔ hξ hObjective hConstraints hKKT

/-- Helper for Chapter13 Theorem 13.5.1: every nontrivial combination of two Hermitian
eigenvectors with negative eigenvalues has strictly negative quadratic value. -/
theorem negativeQuadraticOnEigenvectorPairCombination
    {H : MatrixN n} (hH : H.IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    {a b : ℝ}
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0)
    (hab : ¬ (a = 0 ∧ b = 0)) :
    inner ℝ (a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j)
      (Matrix.toEuclideanLin H (a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j)) < 0 := by
  let e1 := hH.eigenvectorBasis i
  let e2 := hH.eigenvectorBasis j
  have hToEuclidean (k : Fin n) :
      Matrix.toEuclideanLin H (hH.eigenvectorBasis k) = hH.eigenvalues k • hH.eigenvectorBasis k := by
    -- Rewrite the matrix action on each basis vector through the Hermitian eigenvector equation.
    ext l
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact congrArg (fun v ↦ v l) (hH.mulVec_eigenvectorBasis k)
  have hOrtho : inner ℝ e1 e2 = 0 := by
    -- Distinct eigenvectors in the orthonormal Hermitian eigenbasis are orthogonal.
    have hIte := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i j
    simpa [e1, e2, hij, if_neg hij] using hIte
  have hNorm1 : ‖e1‖ = 1 := by
    simpa [e1] using hH.eigenvectorBasis.norm_eq_one i
  have hNorm2 : ‖e2‖ = 1 := by
    simpa [e2] using hH.eigenvectorBasis.norm_eq_one j
  have hUimage :
      Matrix.toEuclideanLin H (a • e1 + b • e2) =
        (a * hH.eigenvalues i) • e1 + (b * hH.eigenvalues j) • e2 := by
    -- Push the matrix action through the linear combination and substitute the two eigenvector
    -- identities once.
    calc
      Matrix.toEuclideanLin H (a • e1 + b • e2)
          = Matrix.toEuclideanLin H (a • e1) + Matrix.toEuclideanLin H (b • e2) := by
              simp [map_add]
      _ = a • Matrix.toEuclideanLin H e1 + b • Matrix.toEuclideanLin H e2 := by
              simp
      _ = a • (hH.eigenvalues i • e1) + b • (hH.eigenvalues j • e2) := by
              rw [hToEuclidean i, hToEuclidean j]
      _ = (a * hH.eigenvalues i) • e1 + (b * hH.eigenvalues j) • e2 := by
              simp [smul_smul]
  rw [show a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j = a • e1 + b • e2 by rfl]
  rw [hUimage]
  have hExpand :
      inner ℝ (a • e1 + b • e2) ((a * hH.eigenvalues i) • e1 + (b * hH.eigenvalues j) • e2) =
        a ^ 2 * hH.eigenvalues i + b ^ 2 * hH.eigenvalues j := by
    -- Orthonormality kills the cross terms and leaves only the two squared coefficients.
    calc
      inner ℝ (a • e1 + b • e2) ((a * hH.eigenvalues i) • e1 + (b * hH.eigenvalues j) • e2)
          = a ^ 2 * hH.eigenvalues i * ‖e1‖ ^ 2 + b ^ 2 * hH.eigenvalues j * ‖e2‖ ^ 2 := by
              simp [inner_add_left, inner_add_right, real_inner_smul_right, hOrtho,
                real_inner_comm]
              ring
      _ = a ^ 2 * hH.eigenvalues i + b ^ 2 * hH.eigenvalues j := by
              simp [hNorm1, hNorm2]
  rw [hExpand]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      exact hab ⟨ha, hb⟩
    -- If `a = 0`, the remaining negative eigenvector direction already gives strict negativity.
    have hbSq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith
  · -- Otherwise the `i`-eigenvector component already contributes a strictly negative term.
    have haSq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hTerm2 : b ^ 2 * hH.eigenvalues j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hjNeg.le
    nlinarith

/-- Helper for Chapter13 Theorem 13.5.1: inside the plane generated by two Hermitian
negative-eigenvalue directions, one can choose a nonzero combination orthogonal to any prescribed
normal while keeping the quadratic value negative. -/
theorem existsNegativeEigenplaneCombination_orthogonalTo
    {H : MatrixN n} (hH : H.IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (p : StepVector n)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0) :
    ∃ a b : ℝ,
      ¬ (a = 0 ∧ b = 0) ∧
      inner ℝ p (a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j) = 0 ∧
      inner ℝ (a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j)
        (Matrix.toEuclideanLin H (a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j)) < 0 := by
  by_cases hp :
      inner ℝ p (hH.eigenvectorBasis i) = 0 ∧
        inner ℝ p (hH.eigenvectorBasis j) = 0
  · refine ⟨1, 0, ?_, ?_, ?_⟩
    · -- If the normal already annihilates the first eigenvector, use that basis vector directly.
      intro h
      exact one_ne_zero h.1
    · simp [hp.1]
    · exact
        negativeQuadraticOnEigenvectorPairCombination
          (hH := hH) hij hiNeg hjNeg <|
          by
            intro h
            exact zero_ne_one h.1.symm
  · refine
      ⟨inner ℝ p (hH.eigenvectorBasis j), -inner ℝ p (hH.eigenvectorBasis i), ?_, ?_, ?_⟩
    · -- The orthogonality coefficients cannot both vanish, or else `hp` would hold.
      intro hab
      apply hp
      rcases hab with ⟨ha, hb⟩
      constructor
      · simpa [ha] using hb
      · simpa [hb] using ha
    · -- The chosen coefficients solve the one-row orthogonality equation by cancellation.
      simp [inner_add_right, real_inner_smul_right]
      ring
    · have hNotBothZero :
          ¬
            (inner ℝ p (hH.eigenvectorBasis j) = 0 ∧
              -inner ℝ p (hH.eigenvectorBasis i) = 0) := by
        intro hab
        apply hp
        rcases hab with ⟨ha, hb⟩
        constructor
        · linarith
        · exact ha
      -- Reuse the explicit negative quadratic computation on the chosen orthogonal combination.
      exact
        negativeQuadraticOnEigenvectorPairCombination
          (hH := hH) hij hiNeg hjNeg hNotBothZero

/-- Helper for Chapter13 Theorem 13.5.1: applying the shifted Hessian to `dStar` expands to the
base Hessian term together with the trust-region and residual-image penalty terms. -/
theorem cdtShiftedHessian_apply_eq
    {B : MatrixN n} {A : JacobianMatrix n m} {lambdaStar muStar : ℝ}
    (dStar : StepVector n) :
    Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) dStar =
      Matrix.toEuclideanLin B dStar +
        lambdaStar • dStar +
        muStar • Matrix.toEuclideanLin (A * A.transpose) dStar := by
  -- Expand the shifted Hessian action once so later proofs can stay in the additive normal form.
  change
    WithLp.toLp 2 ((cdtShiftedHessian B A lambdaStar muStar).mulVec dStar.ofLp) =
      WithLp.toLp 2 (B.mulVec dStar.ofLp) +
        lambdaStar • dStar +
        muStar • WithLp.toLp 2 ((A * A.transpose).mulVec dStar.ofLp)
  simp [cdtShiftedHessian, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, add_assoc, add_left_comm,
    add_comm]
  abel_nf

/-- Helper for Chapter13 Theorem 13.5.1: the residual image `A (c + Aᵀ dStar)` splits as
`A c + A Aᵀ dStar`. -/
theorem cdtResidualImage_eq
    {A : JacobianMatrix n m} {c : ConstraintVector m} (dStar : StepVector n) :
    Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) =
      Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
  -- Push the linear action of `A` through the affine residual definition and collapse `A Aᵀ`.
  calc
    Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)
        = Matrix.toEuclideanLin A (c + Matrix.toEuclideanLin A.transpose dStar) := by
            rfl
    _ = Matrix.toEuclideanLin A c +
          Matrix.toEuclideanLin A (Matrix.toEuclideanLin A.transpose dStar) := by
            rw [map_add]
    _ = Matrix.toEuclideanLin A c + Matrix.toEuclideanLin (A * A.transpose) dStar := by
            ext i
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter13 Theorem 13.5.1: the CDT stationarity equation is equivalent to the
additive normal form `B dStar + g + λ dStar + μ A (c + Aᵀ dStar) = 0`. -/
theorem cdtOptimalityPair_stationarity_eq_zero
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar) :
    Matrix.toEuclideanLin B dStar + g +
      (lambdaStar • dStar + muStar • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) =
        0 := by
  -- Rewrite the shifted-Hessian stationarity identity into the source additive form with the
  -- residual image `A (c + Aᵀ dStar)`.
  have hZero :
      Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) dStar +
        (g + muStar • Matrix.toEuclideanLin A c) = 0 := by
    exact eq_neg_iff_add_eq_zero.mp hOptimality.stationarity
  calc
    Matrix.toEuclideanLin B dStar + g +
        (lambdaStar • dStar + muStar • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar))
      = Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) dStar +
          (g + muStar • Matrix.toEuclideanLin A c) := by
            rw [cdtShiftedHessian_apply_eq, cdtResidualImage_eq, smul_add]
            abel_nf
    _ = 0 := hZero

/-- Helper for Chapter13 Theorem 13.5.1: in the both-active collinear branch, stationarity
depends only on the combined coefficient `λ + η μ`, so every nonnegative pair with the same
combination is again an optimality pair. -/
theorem isCdtOptimalityPair_of_sameCollinearMultiplierCombination
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar eta lambda mu : ℝ}
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hCollinear :
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = eta • dStar)
    (hlambda : 0 ≤ lambda) (hmu : 0 ≤ mu)
    (hSame : lambda + eta * mu = lambdaStar + eta * muStar) :
    IsCdtOptimalityPair B g A c Δ ξ dStar lambda mu := by
  have hComboZero :
      Matrix.toEuclideanLin B dStar + g + (lambdaStar + eta * muStar) • dStar = 0 := by
    -- Collapse the source additive stationarity form through the collinearity identity.
    have hZero := cdtOptimalityPair_stationarity_eq_zero (B := B) (g := g) (A := A) (c := c)
      (Δ := Δ) (ξ := ξ) (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hOptimality
    rw [hCollinear, smul_smul] at hZero
    rw [show muStar * eta = eta * muStar by ring, ← add_smul] at hZero
    simpa [add_assoc, add_left_comm, add_comm] using hZero
  refine
    { lambda_nonneg := hlambda
      mu_nonneg := hmu
      stationarity := ?_
      trustRegionComplementarity := ?_
      residualComplementarity := ?_ }
  · -- Rebuild the original stationarity field from the same combined coefficient.
    rw [eq_neg_iff_add_eq_zero]
    calc
      Matrix.toEuclideanLin (cdtShiftedHessian B A lambda mu) dStar +
          (g + mu • Matrix.toEuclideanLin A c)
        = Matrix.toEuclideanLin B dStar + g +
            (lambda • dStar + mu • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) := by
              rw [cdtShiftedHessian_apply_eq, cdtResidualImage_eq, smul_add]
              abel_nf
      _ = Matrix.toEuclideanLin B dStar + g + (lambda + eta * mu) • dStar := by
            rw [hCollinear, smul_smul, show mu * eta = eta * mu by ring, ← add_smul]
      _ = Matrix.toEuclideanLin B dStar + g + (lambdaStar + eta * muStar) • dStar := by
            rw [hSame]
      _ = 0 := hComboZero
  · -- The trust-region complementarity term vanishes because the trust constraint is active.
    simp [hTrustActive]
  · -- The residual complementarity term vanishes because the residual constraint is active.
    simp [hResidualActive]

/-- Helper for Chapter13 Theorem 13.5.1: in the both-active collinear branch, uniqueness of the
multiplier pair forces `η > 0` and hence `lambdaStar = muStar = 0`. -/
theorem collinearResidualImage_zeroMultipliers_of_unique
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar eta : ℝ}
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hCollinear :
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = eta • dStar)
    (hUnique :
      ∀ {lambda mu},
        IsCdtOptimalityPair B g A c Δ ξ dStar lambda mu →
          lambda = lambdaStar ∧ mu = muStar) :
    0 < eta ∧ lambdaStar = 0 ∧ muStar = 0 := by
  have hEtaPos : 0 < eta := by
    by_cases hEtaZero : eta = 0
    · -- If `η = 0`, the residual multiplier can vary freely while preserving stationarity.
      have hAlt :
          IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar (muStar + 1) :=
        isCdtOptimalityPair_of_sameCollinearMultiplierCombination
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) (dStar := dStar)
          (lambdaStar := lambdaStar) (muStar := muStar) (eta := eta)
          (lambda := lambdaStar) (mu := muStar + 1)
          hOptimality hTrustActive hResidualActive hCollinear
          hOptimality.lambda_nonneg (by linarith [hOptimality.mu_nonneg]) (by simp [hEtaZero])
      have hMatch := hUnique hAlt
      linarith
    · by_cases hEtaNeg : eta < 0
      · -- If `η < 0`, shifting one unit from `μ` into `λ` preserves the combined coefficient.
        have hAlt :
            IsCdtOptimalityPair B g A c Δ ξ dStar (lambdaStar - eta) (muStar + 1) :=
          isCdtOptimalityPair_of_sameCollinearMultiplierCombination
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) (dStar := dStar)
            (lambdaStar := lambdaStar) (muStar := muStar) (eta := eta)
            (lambda := lambdaStar - eta) (mu := muStar + 1)
            hOptimality hTrustActive hResidualActive hCollinear
            (by linarith [hOptimality.lambda_nonneg, hEtaNeg]) (by linarith [hOptimality.mu_nonneg])
            (by ring)
        have hMatch := hUnique hAlt
        linarith
      · exact lt_of_le_of_ne (le_of_not_gt hEtaNeg) (Ne.symm hEtaZero)
  let sigma : ℝ := lambdaStar + eta * muStar
  have hSigmaZero : sigma = 0 := by
    by_contra hSigmaNe
    have hSigmaPos : 0 < sigma := by
      have hSigmaNonneg : 0 ≤ sigma := by
        dsimp [sigma]
        nlinarith [hOptimality.lambda_nonneg, hOptimality.mu_nonneg, hEtaPos]
      exact lt_of_le_of_ne hSigmaNonneg (Ne.symm hSigmaNe)
    have hOptZero :
        IsCdtOptimalityPair B g A c Δ ξ dStar sigma 0 :=
      isCdtOptimalityPair_of_sameCollinearMultiplierCombination
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) (dStar := dStar)
        (lambdaStar := lambdaStar) (muStar := muStar) (eta := eta)
        (lambda := sigma) (mu := 0)
        hOptimality hTrustActive hResidualActive hCollinear hSigmaPos.le (by norm_num)
        (by simp [sigma])
    have hOptSplit :
        IsCdtOptimalityPair B g A c Δ ξ dStar (sigma / 2) (sigma / (2 * eta)) :=
      isCdtOptimalityPair_of_sameCollinearMultiplierCombination
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) (dStar := dStar)
        (lambdaStar := lambdaStar) (muStar := muStar) (eta := eta)
        (lambda := sigma / 2) (mu := sigma / (2 * eta))
        hOptimality hTrustActive hResidualActive hCollinear
        (by linarith) (by positivity)
        (by
          have hEtaNe : eta ≠ 0 := ne_of_gt hEtaPos
          field_simp [sigma, hEtaNe]
          ring)
    have hMatchZero := hUnique hOptZero
    have hMatchSplit := hUnique hOptSplit
    have : sigma = sigma / 2 := by
      calc
        sigma = lambdaStar := hMatchZero.1
        _ = sigma / 2 := hMatchSplit.1.symm
    linarith
  have hMuZero : muStar = 0 := by
    dsimp [sigma] at hSigmaZero
    nlinarith [hSigmaZero, hOptimality.lambda_nonneg, hOptimality.mu_nonneg, hEtaPos]
  have hLambdaZero : lambdaStar = 0 := by
    dsimp [sigma] at hSigmaZero
    nlinarith [hSigmaZero, hOptimality.lambda_nonneg, hMuZero]
  exact ⟨hEtaPos, hLambdaZero, hMuZero⟩

/-- Helper for Chapter13 Theorem 13.5.1: after rewriting the CDT objective as the quadratic
Chapter 4 owner and using the source stationarity equation, the objective difference along a
displacement `v` splits into the shifted-Hessian quadratic term plus the two squared-constraint
correction terms. -/
theorem shiftedObjectiveDifference_eq_constraintCorrections
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (v : StepVector n) :
    cdtObjective B g (dStar + v) - cdtObjective B g dStar =
      ((1 : ℝ) / 2) *
          inner ℝ v (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) +
        (lambdaStar / 2) *
          ((cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp -
            (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp) +
        (muStar / 2) *
          ((cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp -
            (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hObjEq : (fun y : StepVector n ↦ cdtObjective B g y) = quadraticObjective B g 0 := by
    funext y
    simp [cdtObjective, quadraticObjective, dotProduct, PiLp.inner_apply, mul_comm,
      add_comm, add_left_comm, add_assoc]
  have hObjectiveExpand :
      cdtObjective B g (dStar + v) =
        cdtObjective B g dStar +
          inner ℝ (Matrix.toEuclideanLin B dStar + g) v +
          ((1 : ℝ) / 2) * inner ℝ v (Matrix.toEuclideanLin B v) := by
    -- Reuse the Chapter 4 quadratic expansion at the reference point `dStar`.
    simpa [hObjEq, gradient_quadraticObjective B g 0 hB dStar, dotProduct, PiLp.inner_apply,
      mul_comm, add_comm, add_left_comm, add_assoc] using
      quadraticObjective_eq_at_reference_add_gradient_displacement B g 0 hB dStar v
  have hObjectiveDiff :
      cdtObjective B g (dStar + v) - cdtObjective B g dStar =
        inner ℝ (Matrix.toEuclideanLin B dStar + g) v +
          ((1 : ℝ) / 2) * inner ℝ v (Matrix.toEuclideanLin B v) := by
    linarith [hObjectiveExpand]
  have hPair0 :
      problem.linearizedConstraintPairing dStar.ofLp v.ofLp 0 =
        -2 * inner ℝ dStar v := by
    -- Normalize the first squared-constraint pairing to the source inner product `⟪dStar, v⟫`.
    simpa [problem, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 v] using
      cdtSquaredConstraintZero_linearizedPairing
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp v.ofLp
  have hPair1 :
      problem.linearizedConstraintPairing dStar.ofLp v.ofLp 1 =
        -2 * inner ℝ (cdtConstraintResidual c A dStar)
          (Matrix.toEuclideanLin A.transpose v) := by
    -- Normalize the second squared-constraint pairing to the source residual inner product.
    simpa [problem, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 v] using
      cdtSquaredConstraintOne_linearizedPairing
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp v.ofLp
  have hStationaryZero :=
    cdtOptimalityPair_stationarity_eq_zero
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar) hOptimality
  have hStationaryPair :
      inner ℝ (Matrix.toEuclideanLin B dStar + g) v =
        (lambdaStar / 2) * problem.linearizedConstraintPairing dStar.ofLp v.ofLp 0 +
          (muStar / 2) * problem.linearizedConstraintPairing dStar.ofLp v.ofLp 1 := by
    -- Pair the stationarity identity with `v` and rewrite the two multiplier terms through the
    -- squared-owner linearized pairings.
    have hAdj :
        inner ℝ (Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) v =
          inner ℝ (cdtConstraintResidual c A dStar) (Matrix.toEuclideanLin A.transpose v) :=
      _root_.inner_toEuclideanLin_eq_inner_transpose A (cdtConstraintResidual c A dStar) v
    have hInnerEq :
        inner ℝ (Matrix.toEuclideanLin B dStar + g) v +
          lambdaStar * inner ℝ dStar v +
          muStar * inner ℝ (Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) v = 0 := by
      simpa [inner_add_left, real_inner_smul_left, add_assoc, add_left_comm, add_comm] using
        congrArg (fun u : StepVector n ↦ inner ℝ u v) hStationaryZero
    rw [hPair0, hPair1]
    have hInnerEq' :
        inner ℝ (Matrix.toEuclideanLin B dStar + g) v +
          lambdaStar * inner ℝ dStar v +
          muStar * inner ℝ (cdtConstraintResidual c A dStar)
            (Matrix.toEuclideanLin A.transpose v) = 0 := by
      simpa [hAdj] using hInnerEq
    nlinarith
  have hConstraint0Eq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp =
        (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp +
          problem.linearizedConstraintPairing dStar.ofLp v.ofLp 0 -
            ‖v‖ ^ (2 : ℕ) := by
    -- Specialize the trust-region ray identity at `t = 1`.
    simpa [problem, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 v,
      WithLp.toLp_ofLp 2 (dStar + v), one_smul, one_mul, one_pow] using
      cdtSquaredConstraintZero_ray_eq
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp v.ofLp 1
  have hConstraint0Diff :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp -
        (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp =
          problem.linearizedConstraintPairing dStar.ofLp v.ofLp 0 -
            ‖v‖ ^ (2 : ℕ) := by
    linarith [hConstraint0Eq]
  have hConstraint1Eq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp =
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp +
          problem.linearizedConstraintPairing dStar.ofLp v.ofLp 1 -
            ‖Matrix.toEuclideanLin A.transpose v‖ ^ (2 : ℕ) := by
    -- Specialize the residual ray identity at `t = 1`.
    simpa [problem, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 v,
      WithLp.toLp_ofLp 2 (dStar + v), one_smul, one_mul, one_pow] using
      cdtSquaredConstraintOne_ray_eq
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp v.ofLp 1
  have hConstraint1Diff :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp -
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp =
          problem.linearizedConstraintPairing dStar.ofLp v.ofLp 1 -
            ‖Matrix.toEuclideanLin A.transpose v‖ ^ (2 : ℕ) := by
    linarith [hConstraint1Eq]
  have hPenalty :
      inner ℝ v (Matrix.toEuclideanLin (A * A.transpose) v) =
        ‖Matrix.toEuclideanLin A.transpose v‖ ^ (2 : ℕ) := by
    -- The `A Aᵀ` quadratic form is the squared norm of `Aᵀ v`.
    have hAdjv :
        inner ℝ (Matrix.toEuclideanLin A (Matrix.toEuclideanLin A.transpose v)) v =
          inner ℝ (Matrix.toEuclideanLin A.transpose v)
            (Matrix.toEuclideanLin A.transpose v) :=
      _root_.inner_toEuclideanLin_eq_inner_transpose A (Matrix.toEuclideanLin A.transpose v) v
    have hPenalty' :
        inner ℝ v (Matrix.toEuclideanLin (A * A.transpose) v) =
          inner ℝ (Matrix.toEuclideanLin A.transpose v)
            (Matrix.toEuclideanLin A.transpose v) := by
      rw [real_inner_comm]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hAdjv
    rw [hPenalty', real_inner_self_eq_norm_sq]
  have hShiftQuadratic :
      inner ℝ v (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) =
        inner ℝ v (Matrix.toEuclideanLin B v) +
          lambdaStar * ‖v‖ ^ (2 : ℕ) +
          muStar * ‖Matrix.toEuclideanLin A.transpose v‖ ^ (2 : ℕ) := by
    -- Expand the shifted Hessian once and collapse the `A Aᵀ` term to a norm square.
    rw [cdtShiftedHessian_apply_eq]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, hPenalty]
  -- Collect the stationary linear term, the Hessian quadratic term, and the two constraint
  -- differences into the single correction formula.
  calc
    cdtObjective B g (dStar + v) - cdtObjective B g dStar
        = inner ℝ (Matrix.toEuclideanLin B dStar + g) v +
            ((1 : ℝ) / 2) * inner ℝ v (Matrix.toEuclideanLin B v) := hObjectiveDiff
    _ =
          ((1 : ℝ) / 2) *
              inner ℝ v (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) +
            (lambdaStar / 2) *
              ((cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp -
                (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp) +
            (muStar / 2) *
              ((cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp -
                (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp) := by
          rw [hStationaryPair, hConstraint0Diff, hConstraint1Diff, hShiftQuadratic]
          ring

/-- Helper for Chapter13 Theorem 13.5.1: in the both-active collinear branch, uniqueness of the
multiplier pair collapses the shifted Hessian to `B`, and local optimality along inward feasible
rays rules out two negative eigenvalues. -/
theorem collinearResidualImage_hasAtMostOneNegativeEigenvalue
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar eta : ℝ}
    (hB : B.IsSymm) (hDeltaPos : 0 < Δ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hUnique :
      ∀ {lambda mu},
        IsCdtOptimalityPair B g A c Δ ξ dStar lambda mu →
          lambda = lambdaStar ∧ mu = muStar)
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hCollinear :
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = eta • dStar) :
    (cdtShiftedHessian B A lambdaStar muStar).HasAtMostOneNegativeEigenvalue := by
  let H := cdtShiftedHessian B A lambdaStar muStar
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  have hCollapse :
      0 < eta ∧ lambdaStar = 0 ∧ muStar = 0 := by
    -- Route correction: the collinear branch is closed by collapsing the multiplier family
    -- before any spectral contradiction is attempted.
    simpa [rStar] using
      collinearResidualImage_zeroMultipliers_of_unique
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar) (eta := eta)
        hOptimality hTrustActive hResidualActive hCollinear hUnique
  rcases hCollapse with ⟨hEtaPos, hLambdaZero, hMuZero⟩
  have hHerm : H.IsHermitian := cdtShiftedHessian_isHermitian hB A lambdaStar muStar
  have hH_eq : H = B := by
    simp [H, cdtShiftedHessian, hLambdaZero, hMuZero]
  have hDeltaNonneg : 0 ≤ Δ := hDeltaPos.le
  have hXiNonneg : 0 ≤ ξ := by
    rw [← hResidualActive]
    exact norm_nonneg rStar
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 := by
    rw [cdtSquaredProblem_constraint_zero]
    nlinarith [hTrustActive]
  have hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 := by
    rw [cdtSquaredProblem_constraint_one]
    nlinarith [hResidualActive]
  have hObjectiveDifferenceZeroShift (v : StepVector n) :
      cdtObjective B g (dStar + v) - cdtObjective B g dStar =
        ((1 : ℝ) / 2) * inner ℝ v (Matrix.toEuclideanLin B v) := by
    -- After the multiplier collapse, the correction terms vanish and only the `B` quadratic
    -- remains.
    have hDiff :=
      shiftedObjectiveDifference_eq_constraintCorrections
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar) hB hOptimality v
    rw [hLambdaZero, hMuZero] at hDiff
    simpa [cdtShiftedHessian] using hDiff
  have hHalfspaceNonneg :
      ∀ v : StepVector n, inner ℝ dStar v < 0 →
        0 ≤ inner ℝ v (Matrix.toEuclideanLin B v) := by
    intro v hvInward
    have hPair0Pos :
        0 < (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp v.ofLp 0 := by
      -- The inward ray opens the active trust-region square at first order.
      rw [cdtSquaredConstraintZero_linearizedPairing]
      nlinarith
    have hResidualPair :
        inner ℝ rStar (Matrix.toEuclideanLin A.transpose v) = eta * inner ℝ dStar v := by
      calc
        inner ℝ rStar (Matrix.toEuclideanLin A.transpose v)
            = inner ℝ (Matrix.toEuclideanLin A rStar) v := by
                simpa using
                  (_root_.inner_toEuclideanLin_eq_inner_transpose A rStar v).symm
        _ = inner ℝ (eta • dStar) v := by rw [hCollinear]
        _ = eta * inner ℝ dStar v := by rw [real_inner_smul_left]
    have hPair1Pos :
        0 < (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp v.ofLp 1 := by
      -- Collinearity identifies the residual linear term with the same inward pairing.
      rw [cdtSquaredConstraintOne_linearizedPairing]
      nlinarith [hResidualPair, hEtaPos, hvInward]
    rcases
        cdtSquaredConstraintZero_nonneg_on_small_segment_of_active_pairing_pos
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (x := dStar.ofLp) (d := v.ofLp) hTrustActiveSq hPair0Pos with
      ⟨δ0, hδ0Pos, hδ0Prop⟩
    rcases
        cdtSquaredConstraintOne_nonneg_on_small_segment_of_active_pairing_pos
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (x := dStar.ofLp) (d := v.ofLp) hResidualActiveSq hPair1Pos with
      ⟨δ1, hδ1Pos, hδ1Prop⟩
    let δ : ℝ := min δ0 δ1
    have hδPos : 0 < δ := lt_min hδ0Pos hδ1Pos
    have hδMem0 : δ ∈ Set.Icc (0 : ℝ) δ0 := ⟨hδPos.le, min_le_left _ _⟩
    have hδMem1 : δ ∈ Set.Icc (0 : ℝ) δ1 := ⟨hδPos.le, min_le_right _ _⟩
    have hConstraint0Nonneg :
        0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar.ofLp + δ • v.ofLp) := by
      exact hδ0Prop δ hδMem0
    have hConstraint1Nonneg :
        0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar.ofLp + δ • v.ofLp) := by
      exact hδ1Prop δ hδMem1
    have hConstraint0Nonneg' :
        0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • v).ofLp := by
      simpa using hConstraint0Nonneg
    have hConstraint1Nonneg' :
        0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • v).ofLp := by
      simpa using hConstraint1Nonneg
    have hTrustSq :
        ‖dStar + δ • v‖ ^ (2 : ℕ) ≤ Δ ^ 2 := by
      rw [cdtSquaredProblem_constraint_zero] at hConstraint0Nonneg'
      nlinarith
    have hResidualSq :
        ‖cdtConstraintResidual c A (dStar + δ • v)‖ ^ (2 : ℕ) ≤ ξ ^ 2 := by
      rw [cdtSquaredProblem_constraint_one] at hConstraint1Nonneg'
      nlinarith
    have hStepSquared :
        (dStar + δ • v).ofLp ∈ cdtSquaredFeasibleSet Δ ξ c A := ⟨hTrustSq, hResidualSq⟩
    have hStepFeasible : dStar + δ • v ∈ cdtFeasibleSet Δ ξ c A := by
      exact
        (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          hDeltaNonneg hXiNonneg (dStar + δ • v).ofLp).1 hStepSquared
    have hObjectiveNonneg :
        0 ≤ cdtObjective B g (dStar + δ • v) - cdtObjective B g dStar := by
      have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + δ • v) hStepFeasible
      linarith
    have hScaledNonneg :
        0 ≤ inner ℝ (δ • v) (Matrix.toEuclideanLin B (δ • v)) := by
      have hDiff := hObjectiveDifferenceZeroShift (δ • v)
      linarith
    have hScale :
        inner ℝ (δ • v) (Matrix.toEuclideanLin B (δ • v)) =
          δ ^ (2 : ℕ) * inner ℝ v (Matrix.toEuclideanLin B v) := by
      -- The quadratic form scales by `δ²` along the chosen feasible ray.
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    by_contra hNegQ
    have hNegQ' : inner ℝ v (Matrix.toEuclideanLin B v) < 0 := lt_of_not_ge hNegQ
    have hDeltaSqPos : 0 < δ ^ (2 : ℕ) := by positivity
    nlinarith [hScaledNonneg, hScale, hNegQ', hDeltaSqPos]
  rw [Matrix.hasAtMostOneNegativeEigenvalue_iff hHerm]
  intro i j hij
  rintro ⟨hiNeg, hjNeg⟩
  obtain ⟨a, b, hab, hOrth, hNeg⟩ :=
    existsNegativeEigenplaneCombination_orthogonalTo hHerm hij dStar hiNeg hjNeg
  let w : StepVector n := a • hHerm.eigenvectorBasis i + b • hHerm.eigenvectorBasis j
  have hOrthW : inner ℝ dStar w = 0 := by
    simpa [w] using hOrth
  have hNegW : inner ℝ w (Matrix.toEuclideanLin B w) < 0 := by
    simpa [w, hH_eq] using hNeg
  let f : ℝ → ℝ := fun t ↦
    inner ℝ (w - t • dStar) (Matrix.toEuclideanLin B (w - t • dStar))
  have hfCont : Continuous f := by
    let ray : ℝ → StepVector n := fun t ↦ w - t • dStar
    have hRayCont : Continuous ray :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hImageCont :
        Continuous fun t : ℝ ↦ Matrix.toEuclideanLin B (ray t) :=
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)).continuous.comp hRayCont
    simpa [f, ray] using hRayCont.inner hImageCont
  have hfZero : f 0 < 0 := by
    simpa [f] using hNegW
  have hNegNhds : {t : ℝ | f t < 0} ∈ nhds (0 : ℝ) := by
    exact (isOpen_lt hfCont continuous_const).mem_nhds hfZero
  rcases Metric.mem_nhds_iff.mp hNegNhds with ⟨ε, hεPos, hεBall⟩
  let ε' : ℝ := ε / 2
  have hε'Pos : 0 < ε' := by positivity
  have hε'Ball : ε' ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hAbs : |ε'| = ε' := abs_of_nonneg (by positivity)
    rw [sub_zero, hAbs]
    dsimp [ε']
    linarith
  let v : StepVector n := w - ε' • dStar
  have hNegV : inner ℝ v (Matrix.toEuclideanLin B v) < 0 := by
    have : f ε' < 0 := hεBall hε'Ball
    simpa [f, v] using this
  have hInnerSelfPos : 0 < inner ℝ dStar dStar := by
    rw [real_inner_self_eq_norm_sq, hTrustActive]
    exact sq_pos_of_pos hDeltaPos
  have hInwardV : inner ℝ dStar v < 0 := by
    -- A short move toward `-dStar` turns the orthogonal negative direction into an inward one.
    have hInnerVEq :
        inner ℝ dStar v = -ε' * inner ℝ dStar dStar := by
      simp [v, hOrthW, inner_sub_right, real_inner_smul_right]
    rw [hInnerVEq]
    nlinarith [hε'Pos, hInnerSelfPos]
  exact not_lt_of_ge (hHalfspaceNonneg v hInwardV) hNegV

/-- Helper for Chapter13 Theorem 13.5.1: the squared-owner objective is `C²` at every point, so
the Chapter 8 second-order necessary condition applies directly to the transported CDT quadratic.
-/
theorem cdtSquaredConstrainedProblem_objectiveContDiffAt
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (x : Fin n → ℝ) :
    ContDiffAt ℝ 2 (cdtSquaredConstrainedProblem B g A c Δ ξ).objective x := by
  have hToLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → StepVector n) x :=
    PiLp.contDiff_toLp.contDiffAt
  have hMulVec :
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦ Matrix.toEuclideanLin B (WithLp.toLp 2 z)) x := by
    -- The matrix action is linear, so composing it with the `ℓ₂` transport keeps `C²`
    -- regularity.
    exact
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)).contDiff.contDiffAt.comp _ hToLp
  have hQuad :
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦
          inner ℝ (WithLp.toLp 2 z) (Matrix.toEuclideanLin B (WithLp.toLp 2 z))) x :=
    hToLp.inner ℝ hMulVec
  have hLin :
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦ inner ℝ g (WithLp.toLp 2 z)) x :=
    contDiffAt_const.inner ℝ hToLp
  -- Expand the transported CDT objective into its linear and quadratic pieces.
  change
    ContDiffAt ℝ 2
      (fun z : Fin n → ℝ ↦
        inner ℝ g (WithLp.toLp 2 z) +
          ((1 : ℝ) / 2) *
            inner ℝ (WithLp.toLp 2 z) (Matrix.toEuclideanLin B (WithLp.toLp 2 z))) x
  simpa [smul_eq_mul, add_assoc, add_left_comm, add_comm] using
    (hLin.add (contDiffAt_const.mul hQuad))

/-- Helper for Chapter13 Theorem 13.5.1: each squared-owner constraint is `C²` at every point,
so the trust-region and residual owners fit the Chapter 8 second-order API without further
transport. -/
theorem cdtSquaredConstrainedProblem_constraintContDiffAt
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} (i : Fin 2) (x : Fin n → ℝ) :
    ContDiffAt ℝ 2 ((cdtSquaredConstrainedProblem B g A c Δ ξ).constraint i) x := by
  have hToLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → StepVector n) x :=
    PiLp.contDiff_toLp.contDiffAt
  fin_cases i
  · have hNormSq :
        ContDiffAt ℝ 2 (fun z : Fin n → ℝ ↦ ‖WithLp.toLp 2 z‖ ^ (2 : ℕ)) x := by
      change
        ContDiffAt ℝ 2
          ((fun y : StepVector n ↦ ‖y‖ ^ (2 : ℕ)) ∘
            (WithLp.toLp 2 : (Fin n → ℝ) → StepVector n)) x
      simpa [Function.comp] using (contDiff_norm_sq ℝ).contDiffAt.comp x hToLp
    -- The trust-region owner is a constant minus the transported norm square.
    change ContDiffAt ℝ 2 (fun z : Fin n → ℝ ↦ Δ ^ 2 - ‖WithLp.toLp 2 z‖ ^ (2 : ℕ)) x
    simpa using contDiffAt_const.sub hNormSq
  · have hResidual :
        ContDiffAt ℝ 2
          (fun z : Fin n → ℝ ↦ cdtConstraintResidual c A (WithLp.toLp 2 z)) x := by
      have hLinearMap :
          ContDiff ℝ 2
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose) :
              StepVector n → ConstraintVector m) :=
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)).contDiff
      have hLin :
          ContDiffAt ℝ 2
            (fun z : Fin n → ℝ ↦ Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 z)) x := by
        exact hLinearMap.contDiffAt.comp x hToLp
      -- The residual owner is affine in the transported CDT point.
      simpa [cdtConstraintResidual, add_assoc, add_left_comm, add_comm] using
        contDiffAt_const.add hLin
    have hNormSq :
        ContDiffAt ℝ 2
          (fun z : Fin n → ℝ ↦ ‖cdtConstraintResidual c A (WithLp.toLp 2 z)‖ ^ (2 : ℕ)) x := by
      change
        ContDiffAt ℝ 2
          ((fun y : ConstraintVector m ↦ ‖y‖ ^ (2 : ℕ)) ∘
            (fun z : Fin n → ℝ ↦ cdtConstraintResidual c A (WithLp.toLp 2 z))) x
      simpa [Function.comp] using (contDiff_norm_sq ℝ).contDiffAt.comp x hResidual
    -- The residual owner is the same constant-minus-square pattern.
    change
      ContDiffAt ℝ 2
        (fun z : Fin n → ℝ ↦ ξ ^ 2 - ‖cdtConstraintResidual c A (WithLp.toLp 2 z)‖ ^ (2 : ℕ)) x
    simpa using contDiffAt_const.sub hNormSq

/-- Helper for Chapter13 Theorem 13.5.1: with the halved multiplier vector
`![lambdaStar / 2, muStar / 2]`, the squared-owner Euclidean Lagrangian gradient is exactly the
CDT shifted-Hessian affine normal form. -/
theorem cdtSquaredEuclideanLagrangianGradient_eq_shiftedAffine
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm) (x : StepVector n) :
    gradient
        ((cdtSquaredConstrainedProblem B g A c Δ ξ).euclideanLagrangian
          ![lambdaStar / 2, muStar / 2])
        x =
      Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) x +
        (g + muStar • Matrix.toEuclideanLin A c) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hObjective :
      DifferentiableAt ℝ problem.objective x.ofLp :=
    cdtSquaredConstrainedProblem_objectiveDifferentiableAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hB x.ofLp
  have hConstraints :
      problem.HasConstraintGradientsAt x.ofLp :=
    cdtSquaredConstrainedProblem_hasConstraintGradientsAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) x.ofLp
  -- Rewrite the generic Chapter 8 Lagrangian gradient through the explicit CDT objective and
  -- constraint gradients.
  rw [problem.gradient_euclideanLagrangian_eq_objective_sub_sum
    x.ofLp ![lambdaStar / 2, muStar / 2] hObjective hConstraints]
  have hObjGrad :
      gradient problem.euclideanObjective (WithLp.toLp 2 x.ofLp) =
        Matrix.toEuclideanLin B x + g := by
    simpa [problem, WithLp.toLp_ofLp 2 x] using
      cdtSquaredObjective_gradient
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) hB x
  have hCon0 :
      gradient (problem.euclideanConstraint 0) (WithLp.toLp 2 x.ofLp) =
        -(2 : ℝ) • x := by
    simpa [problem, WithLp.toLp_ofLp 2 x] using
      cdtSquaredConstraintZero_gradient
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) x
  have hCon1 :
      gradient (problem.euclideanConstraint 1) (WithLp.toLp 2 x.ofLp) =
        -(2 : ℝ) • Matrix.toEuclideanLin A (cdtConstraintResidual c A x) := by
    simpa [problem, WithLp.toLp_ofLp 2 x] using
      cdtSquaredConstraintOne_gradient
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) x
  have hHalfLambda :
      ![lambdaStar / 2, muStar / 2] 0 • (-(2 : ℝ) • x) = -(lambdaStar • x) := by
    simp [smul_smul]
  have hHalfMu :
      ![lambdaStar / 2, muStar / 2] 1 • (-(2 : ℝ) • Matrix.toEuclideanLin A (cdtConstraintResidual c A x)) =
        -(muStar • Matrix.toEuclideanLin A (cdtConstraintResidual c A x)) := by
    simp [smul_smul]
  rw [hObjGrad, Fin.sum_univ_two, hCon0, hCon1]
  calc
    Matrix.toEuclideanLin B x + g -
        (![lambdaStar / 2, muStar / 2] 0 • (-(2 : ℝ) • x) +
          ![lambdaStar / 2, muStar / 2] 1 •
            (-(2 : ℝ) • Matrix.toEuclideanLin A (cdtConstraintResidual c A x)))
      = Matrix.toEuclideanLin B x + g +
          (lambdaStar • x +
            muStar • Matrix.toEuclideanLin A (cdtConstraintResidual c A x)) := by
              rw [hHalfLambda, hHalfMu]
              abel_nf
    _ = Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) x +
          (g + muStar • Matrix.toEuclideanLin A c) := by
            rw [cdtShiftedHessian_apply_eq, cdtResidualImage_eq, smul_add]
            abel_nf

/-- Helper for Chapter13 Theorem 13.5.1: the squared-owner Lagrangian Hessian quadratic at
`dStar.ofLp` agrees with the quadratic form of `B + lambdaStar I + muStar A Aᵀ`. -/
theorem cdtSquaredLagrangianHessianQuadratic_eq_shiftedQuadratic
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm) (v : StepVector n) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).lagrangianHessianQuadratic
        dStar.ofLp ![lambdaStar / 2, muStar / 2] v.ofLp =
      inner ℝ v (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let H := cdtShiftedHessian B A lambdaStar muStar
  have hGradEq :
      gradient (problem.euclideanLagrangian ![lambdaStar / 2, muStar / 2]) =
        fun x : StepVector n ↦
          Matrix.toEuclideanLin H x + (g + muStar • Matrix.toEuclideanLin A c) := by
    -- Freeze the affine normal form of the transported Lagrangian gradient so the Hessian is
    -- just the derivative of its linear part.
    funext x
    simpa [problem, H] using
      cdtSquaredEuclideanLagrangianGradient_eq_shiftedAffine
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (lambdaStar := lambdaStar) (muStar := muStar) hB x
  have hFDeriv :
      fderiv ℝ (gradient (problem.euclideanLagrangian ![lambdaStar / 2, muStar / 2])) dStar =
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H) := by
    -- Differentiate the affine normal form once; the constant term vanishes from the Hessian.
    rw [hGradEq]
    simpa using
      ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H)).hasFDerivAt.add_const
        (g + muStar • Matrix.toEuclideanLin A c)).fderiv
  -- Unfold the Chapter 8 Hessian quadratic and substitute the affine derivative of the gradient.
  rw [problem.lagrangianHessianQuadratic_eq]
  change
    inner ℝ v
      (fderiv ℝ (gradient (problem.euclideanLagrangian ![lambdaStar / 2, muStar / 2])) dStar v) =
        inner ℝ v (Matrix.toEuclideanLin H v)
  rw [hFDeriv]
  rfl

/-- Helper for Chapter13 Theorem 13.5.1: every sequential-null direction for the squared owner
has nonnegative quadratic value for the shifted CDT Hessian. -/
private theorem shiftedQuadraticNonneg_of_memSequentialNull
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar v : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hLocalMin :
      IsLocalMinOn
        (cdtSquaredConstrainedProblem B g A c Δ ξ).objective
        (cdtSquaredConstrainedProblem B g A c Δ ξ).feasibleSet
        dStar.ofLp)
    (hObjectiveC2 :
      ContDiffAt ℝ 2 (cdtSquaredConstrainedProblem B g A c Δ ξ).objective dStar.ofLp)
    (hConstraintC2 :
      ∀ i : Fin 2,
        ContDiffAt ℝ 2 ((cdtSquaredConstrainedProblem B g A c Δ ξ).constraint i) dStar.ofLp)
    (hCQ :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).ConstraintQualificationAt dStar.ofLp)
    (hKKT :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).IsKKTPoint
        dStar.ofLp
        ![lambdaStar / 2, muStar / 2])
    (hd :
      v.ofLp ∈
        (cdtSquaredConstrainedProblem B g A c Δ ξ).sequentialNullConstraintDirections
          dStar.ofLp
          ![lambdaStar / 2, muStar / 2]) :
    0 ≤ inner ℝ v (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let lamSq : Fin 2 → ℝ := ![lambdaStar / 2, muStar / 2]
  have hSecondOrder :
      0 ≤ problem.lagrangianHessianQuadratic dStar.ofLp lamSq v.ofLp :=
    problem.secondOrderNecessaryCondition_on_sequentialNullConstraintDirections
      dStar.ofLp v.ofLp lamSq hLocalMin hObjectiveC2 hConstraintC2 hCQ hKKT hd
  -- Transport the Chapter 8 Hessian quadratic to the explicit shifted-Hessian form used here.
  rw [cdtSquaredLagrangianHessianQuadratic_eq_shiftedQuadratic
    (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
    (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar) hB v] at hSecondOrder
  exact hSecondOrder

/-- Helper for Chapter13 Theorem 13.5.1: under LICQ, a linearized null direction already yields
Chapter 8 sequential-null witness sequences, because the local implicit-function chart preserves
all active constraints exactly while the inactive constraints stay feasible on a small ball. -/
private theorem mem_sequentialNullConstraintDirections_of_mem_linearizedNull_of_licq
    {E I : Set (Fin m)}
    (problem : ConstrainedOptimizationProblem n m E I) (xStar d : Fin n → ℝ)
    (lamStar : Fin m → ℝ)
    (hxStar : xStar ∈ problem)
    (hSetup : problem.ConstraintQualificationSetupAt xStar)
    (hLicq : problem.LicqAt xStar)
    (hKKT : problem.IsKKTPoint xStar lamStar)
    (hd : d ∈ problem.linearizedNullConstraintDirections xStar lamStar) :
    d ∈ problem.sequentialNullConstraintDirections xStar lamStar := by
  classical
  rcases (problem.mem_linearizedNullConstraintDirections_iff_explicit xStar lamStar d).1 hd with
    ⟨_, _, hdNonzero, hEq, hNonneg⟩
  let Active := {i // i ∈ problem.activeConstraintIndexSet xStar}
  letI : Fintype Active := inferInstance
  let xStarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xStar
  let dE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 d
  let activeMap : EuclideanSpace ℝ (Fin n) → Active → ℝ :=
    fun xE j ↦ problem.euclideanConstraint j.1 xE
  let activeDeriv : EuclideanSpace ℝ (Fin n) →L[ℝ] (Active → ℝ) :=
    ContinuousLinearMap.pi fun j : Active ↦
      fderiv ℝ (problem.euclideanConstraint j.1) xStarE
  rcases problem.activeEuclideanConstraintDerivative_hasRightInverse_of_licq xStar hLicq with
    ⟨rightInverse, hRightInverseEq⟩
  have hRightInverse : Function.RightInverse rightInverse activeDeriv := by
    intro u
    ext j
    exact
      problem.activeEuclideanConstraintDerivative_rightInverse_apply
        xStar rightInverse hRightInverseEq u j
  let splitEquiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Active → ℝ) × activeDeriv.ker :=
    ContinuousLinearEquiv.equivOfRightInverse activeDeriv rightInverse hRightInverse
  let coordMap : EuclideanSpace ℝ (Fin n) → (Active → ℝ) × activeDeriv.ker :=
    fun xE ↦
      (activeMap xE, activeDeriv.projKerOfRightInverse rightInverse hRightInverse xE)
  have hcoordMapStrict :
      HasStrictFDerivAt coordMap
        (splitEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] ((Active → ℝ) × activeDeriv.ker)) xStarE := by
    have hactiveMap :
        HasStrictFDerivAt activeMap activeDeriv xStarE := by
      refine hasStrictFDerivAt_pi.2 ?_
      intro j
      exact
        problem.euclideanConstraint_hasStrictFDerivAt_of_contDiffAt xStar j.1
          (hSetup.activeConstraintContDiffAt j.1 j.2)
    have hkernelProj :
        HasStrictFDerivAt
          (fun xE ↦ activeDeriv.projKerOfRightInverse rightInverse hRightInverse xE)
          (activeDeriv.projKerOfRightInverse rightInverse hRightInverse)
          xStarE := by
      exact
        (activeDeriv.projKerOfRightInverse rightInverse hRightInverse).hasStrictFDerivAt
    change HasStrictFDerivAt coordMap
      (activeDeriv.prod (activeDeriv.projKerOfRightInverse rightInverse hRightInverse))
      xStarE
    simpa [coordMap] using hactiveMap.prodMk hkernelProj
  rcases problem.inactiveConstraints_pos_on_smallBall xStar hxStar
      hSetup.hasConstraintGradientsAt with
    ⟨ρInactive, hρInactivePos, hInactiveBall⟩
  let localInv : ((Active → ℝ) × activeDeriv.ker) → EuclideanSpace ℝ (Fin n) :=
    hcoordMapStrict.localInverse coordMap
  let ray : ℝ → (Active → ℝ) × activeDeriv.ker :=
    fun t ↦ coordMap xStarE + t • splitEquiv dE
  let raySolution : ℝ → EuclideanSpace ℝ (Fin n) := localInv ∘ ray
  have hrayZero : ray 0 = coordMap xStarE := by
    simp [ray]
  have hraySolutionZero : raySolution 0 = xStarE := by
    simpa [raySolution, localInv, hrayZero] using
      hcoordMapStrict.localInverse_apply_image
  have hActiveCoord :
      ∀ {xE : EuclideanSpace ℝ (Fin n)} {t : ℝ},
        coordMap xE = coordMap xStarE + t • splitEquiv dE →
          ∀ j : Active,
            problem.euclideanConstraint j.1 xE =
              t * problem.linearizedConstraintPairing xStar d j.1 := by
    intro xE t hcoord j
    have hcoordEval :
        problem.euclideanConstraint j.1 xE =
          problem.euclideanConstraint j.1 xStarE + t * ((splitEquiv dE).1 j) := by
      have hfst := congrArg Prod.fst hcoord
      have hEval := congrArg (fun u : Active → ℝ ↦ u j) hfst
      simpa [coordMap, activeMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hEval
    have hbaseZero :
        problem.euclideanConstraint j.1 xStarE = 0 := by
      change problem.constraint j.1 xStar = 0
      exact
        problem.constraint_eq_zero_of_mem_activeConstraintIndexSet
          xStar hxStar j.2
    have hsplit :
        (splitEquiv dE).1 j = activeDeriv dE j := by
      simpa [splitEquiv] using
        (ContinuousLinearEquiv.fst_equivOfRightInverse
          activeDeriv rightInverse hRightInverse dE)
    calc
      problem.euclideanConstraint j.1 xE
          = problem.euclideanConstraint j.1 xStarE + t * ((splitEquiv dE).1 j) :=
            hcoordEval
      _ = t * ((splitEquiv dE).1 j) := by rw [hbaseZero, zero_add]
      _ = t * activeDeriv dE j := by rw [hsplit]
      _ =
          t *
            fderiv ℝ (problem.euclideanConstraint j.1) (WithLp.toLp 2 xStar)
              (WithLp.toLp 2 d) := by
            rfl
      _ = t * problem.linearizedConstraintPairing xStar d j.1 := by
            rw [problem.linearizedConstraintPairing_eq_euclideanConstraint xStar d j.1]
  have hrayHasDerivAt : HasDerivAt ray (splitEquiv dE) 0 := by
    simpa [ray, one_smul] using
      ((((hasDerivAt_id (0 : ℝ)).smul_const (splitEquiv dE)).const_add
        (coordMap xStarE)))
  have hraySolutionHasDerivAt : HasDerivAt raySolution dE 0 := by
    have hLocalInv :
        HasFDerivAt localInv
          (splitEquiv.symm :
            ((Active → ℝ) × activeDeriv.ker) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (coordMap xStarE) := by
      exact hcoordMapStrict.to_localInverse.hasFDerivAt
    simpa [raySolution, Function.comp] using
      (hLocalInv.comp_hasDerivAt_of_eq (0 : ℝ) hrayHasDerivAt hrayZero.symm)
  let delta : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hdeltaPos : ∀ k, 0 < delta k := by
    intro k
    positivity
  have hdeltaTendsto : Filter.Tendsto delta Filter.atTop (nhds (0 : ℝ)) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hdeltaTendstoRight :
      Filter.Tendsto delta Filter.atTop (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    exact
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within delta
        hdeltaTendsto
        (Filter.Eventually.of_forall fun k ↦ hdeltaPos k)
  have hRayTendsto :
      Filter.Tendsto ray (nhds (0 : ℝ)) (nhds (coordMap xStarE)) := by
    simpa [hrayZero] using hrayHasDerivAt.continuousAt.tendsto
  have hRayRightInvNear :
      ∀ᶠ t in nhds (0 : ℝ), coordMap (raySolution t) = ray t := by
    exact hRayTendsto.eventually hcoordMapStrict.eventually_right_inverse
  have hLocalInvPointTendsto :
      Filter.Tendsto (fun y : ((Active → ℝ) × activeDeriv.ker) ↦ (localInv y).ofLp)
        (nhds (coordMap xStarE)) (nhds xStar) := by
    have hLocalInvTendsto :
        Filter.Tendsto localInv (nhds (coordMap xStarE)) (nhds xStarE) := by
      exact hcoordMapStrict.localInverse_tendsto
    have hofLpCont : Continuous fun xE : EuclideanSpace ℝ (Fin n) ↦ xE.ofLp := by
      change Continuous (@WithLp.ofLp 2 (Fin n → ℝ))
      exact continuous_induced_dom
    have hofLpTendsto :
        Filter.Tendsto (@WithLp.ofLp 2 (Fin n → ℝ)) (nhds xStarE) (nhds xStar) := by
      simpa [xStarE] using hofLpCont.continuousAt.tendsto
    exact hofLpTendsto.comp hLocalInvTendsto
  have hRayBallNear :
      ∀ᶠ t in nhds (0 : ℝ), (raySolution t).ofLp ∈ Metric.closedBall xStar ρInactive := by
    have hBallMem : Metric.closedBall xStar ρInactive ∈ nhds xStar :=
      Metric.closedBall_mem_nhds xStar hρInactivePos
    exact hRayTendsto.eventually (hLocalInvPointTendsto hBallMem)
  have hRayRightInvTail :
      ∀ᶠ k in Filter.atTop, coordMap (raySolution (delta k)) = ray (delta k) := by
    exact hdeltaTendsto.eventually hRayRightInvNear
  have hRayBallTail :
      ∀ᶠ k in Filter.atTop, (raySolution (delta k)).ofLp ∈ Metric.closedBall xStar ρInactive := by
    exact hdeltaTendsto.eventually hRayBallNear
  have hTail :
      ∀ᶠ k in Filter.atTop,
        coordMap (raySolution (delta k)) = ray (delta k) ∧
          (raySolution (delta k)).ofLp ∈ Metric.closedBall xStar ρInactive := by
    exact hRayRightInvTail.and hRayBallTail
  rw [Filter.eventually_atTop] at hTail
  rcases hTail with ⟨N, hTail⟩
  let xSeq : ℕ → Fin n → ℝ :=
    fun k ↦ if k < N then xStar else (raySolution (delta k)).ofLp
  let dSeq : ℕ → Fin n → ℝ :=
    fun k ↦ (delta k)⁻¹ • (xSeq k - xStar)
  have hFeasibleSeq : ∀ k, xStar + delta k • dSeq k ∈ problem.feasibleSet := by
    intro k
    by_cases hk : k < N
    · simpa [xSeq, dSeq, hk, problem.feasibleSet_eq_setOf_mem] using hxStar
    · have hkTail := hTail k (le_of_not_gt hk)
      have hcoordk : coordMap (raySolution (delta k)) = ray (delta k) := hkTail.1
      have hballk : (raySolution (delta k)).ofLp ∈ Metric.closedBall xStar ρInactive := hkTail.2
      have hstep :
          xStar + delta k • dSeq k = (raySolution (delta k)).ofLp := by
        have hdeltaNe : delta k ≠ 0 := ne_of_gt (hdeltaPos k)
        calc
          xStar + delta k • dSeq k
              = xStar + delta k • ((delta k)⁻¹ • ((raySolution (delta k)).ofLp - xStar)) := by
                  simp [dSeq, xSeq, hk]
          _ = xStar + (delta k * (delta k)⁻¹) • ((raySolution (delta k)).ofLp - xStar) := by
                rw [smul_smul]
          _ = xStar + ((raySolution (delta k)).ofLp - xStar) := by
                rw [mul_inv_cancel₀ hdeltaNe, one_smul]
          _ = (raySolution (delta k)).ofLp := by
                simp [sub_eq_add_neg, add_assoc]
      rw [hstep, problem.feasibleSet_eq_setOf_mem, Set.mem_setOf_eq, problem.mem_iff]
      constructor
      · intro i hiEq
        have hiActive :
            i ∈ problem.activeConstraintIndexSet xStar :=
          (problem.mem_activeConstraintIndexSet_iff xStar i).2 (Or.inl hiEq)
        let j : Active := ⟨i, hiActive⟩
        have hValue :
            problem.euclideanConstraint i (raySolution (delta k)) =
              delta k * problem.linearizedConstraintPairing xStar d i :=
          hActiveCoord hcoordk j
        change problem.euclideanConstraint i (raySolution (delta k)) = 0
        rw [hValue, hEq i (Or.inl hiEq), mul_zero]
      · intro i hiIneq
        by_cases hiActive : i ∈ problem.activeConstraintIndexSet xStar
        · have hiNotEq : i ∉ problem.eqIndices := by
            have hdisj : Disjoint problem.eqIndices problem.ineqIndices := by
              simpa [ConstrainedOptimizationProblem.eqIndices,
                ConstrainedOptimizationProblem.ineqIndices] using
                problem.eqIndices_disjoint_ineqIndices
            exact Set.disjoint_right.mp hdisj hiIneq
          have hiActiveIneq : i ∈ problem.activeIneqIndexSet xStar := by
            rcases (problem.mem_activeConstraintIndexSet_iff xStar i).1 hiActive with hiEq | hi'
            · exact False.elim (hiNotEq hiEq)
            · exact hi'
          let j : Active := ⟨i, hiActive⟩
          have hValue :
              problem.euclideanConstraint i (raySolution (delta k)) =
                delta k * problem.linearizedConstraintPairing xStar d i :=
            hActiveCoord hcoordk j
          change 0 ≤ problem.euclideanConstraint i (raySolution (delta k))
          by_cases hiPos : i ∈ problem.positiveActiveIneqIndexSet xStar lamStar
          · rw [hValue, hEq i (Or.inr hiPos), mul_zero]
          · rw [hValue]
            exact mul_nonneg (hdeltaPos k).le (hNonneg i ⟨hiActiveIneq, hiPos⟩)
        · exact (hInactiveBall hballk hiIneq hiActive).le
  have hTailSlope :
      Filter.Tendsto (fun k ↦ (delta k)⁻¹ • (raySolution (delta k) - xStarE))
        Filter.atTop (nhds dE) := by
    have hSlopeRight :
        Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (raySolution t - xStarE))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds dE) := by
      simpa [hraySolutionZero] using hraySolutionHasDerivAt.tendsto_slope_zero_right
    exact hSlopeRight.comp hdeltaTendstoRight
  have hTailPoint :
      Filter.Tendsto (fun k ↦ ((delta k)⁻¹ • (raySolution (delta k) - xStarE)).ofLp)
        Filter.atTop (nhds d) := by
    have hofLpCont : Continuous fun xE : EuclideanSpace ℝ (Fin n) ↦ xE.ofLp := by
      change Continuous (@WithLp.ofLp 2 (Fin n → ℝ))
      exact continuous_induced_dom
    have hofLpTendsto :
        Filter.Tendsto (fun xE : EuclideanSpace ℝ (Fin n) ↦ xE.ofLp) (nhds dE) (nhds d) := by
      simpa [dE] using hofLpCont.continuousAt.tendsto
    exact hofLpTendsto.comp hTailSlope
  have hDSeqEq :
      ∀ᶠ k in Filter.atTop,
        dSeq k = ((delta k)⁻¹ • (raySolution (delta k) - xStarE)).ofLp := by
    rw [Filter.eventually_atTop]
    refine ⟨N, ?_⟩
    intro k hk
    have hk' : ¬ k < N := not_lt.mpr hk
    simpa [dSeq, xSeq, hk', xStarE] using
      (ofLp_smul_sub ((delta k)⁻¹) (raySolution (delta k)) xStarE).symm
  have hDSeqTendsto : Filter.Tendsto dSeq Filter.atTop (nhds d) := by
    exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hDSeqEq) hTailPoint
  have hZeroPrefix :
      ∀ {i : Fin m}, i ∈ E ∪ problem.positiveActiveIneqIndexSet xStar lamStar →
        problem.constraint i xStar = 0 := by
    intro i hi
    rcases hi with hiEq | hiPos
    · exact hKKT.eq_constraints i hiEq
    · exact
        (problem.mem_activeIneqIndexSet_iff xStar i).1
          ((problem.mem_positiveActiveIneqIndexSet_iff xStar lamStar i).1 hiPos).1 |>.2
  have hZeroSeq :
      ∀ k i,
        i ∈ E ∪ problem.positiveActiveIneqIndexSet xStar lamStar →
          problem.constraint i (xStar + delta k • dSeq k) = 0 := by
    intro k i hi
    by_cases hk : k < N
    · simpa [xSeq, dSeq, hk] using hZeroPrefix hi
    · have hkTail := hTail k (le_of_not_gt hk)
      have hcoordk : coordMap (raySolution (delta k)) = ray (delta k) := hkTail.1
      have hstep :
          xStar + delta k • dSeq k = (raySolution (delta k)).ofLp := by
        have hdeltaNe : delta k ≠ 0 := ne_of_gt (hdeltaPos k)
        calc
          xStar + delta k • dSeq k
              = xStar + delta k • ((delta k)⁻¹ • ((raySolution (delta k)).ofLp - xStar)) := by
                  simp [dSeq, xSeq, hk]
          _ = xStar + (delta k * (delta k)⁻¹) • ((raySolution (delta k)).ofLp - xStar) := by
                rw [smul_smul]
          _ = xStar + ((raySolution (delta k)).ofLp - xStar) := by
                rw [mul_inv_cancel₀ hdeltaNe, one_smul]
          _ = (raySolution (delta k)).ofLp := by
                simp [sub_eq_add_neg, add_assoc]
      rcases hi with hiEq | hiPos
      · have hiActive :
          i ∈ problem.activeConstraintIndexSet xStar :=
            (problem.mem_activeConstraintIndexSet_iff xStar i).2 (Or.inl hiEq)
        let j : Active := ⟨i, hiActive⟩
        have hValue :
            problem.euclideanConstraint i (raySolution (delta k)) =
              delta k * problem.linearizedConstraintPairing xStar d i :=
          hActiveCoord hcoordk j
        rw [hstep]
        change problem.euclideanConstraint i (raySolution (delta k)) = 0
        rw [hValue, hEq i (Or.inl hiEq), mul_zero]
      · have hiActive :
          i ∈ problem.activeConstraintIndexSet xStar := by
            exact
              (problem.mem_activeConstraintIndexSet_iff xStar i).2
                (Or.inr ((problem.mem_positiveActiveIneqIndexSet_iff xStar lamStar i).1 hiPos).1)
        let j : Active := ⟨i, hiActive⟩
        have hValue :
            problem.euclideanConstraint i (raySolution (delta k)) =
              delta k * problem.linearizedConstraintPairing xStar d i :=
          hActiveCoord hcoordk j
        rw [hstep]
        change problem.euclideanConstraint i (raySolution (delta k)) = 0
        rw [hValue, hEq i (Or.inr hiPos), mul_zero]
  exact
    (problem.mem_sequentialNullConstraintDirections_iff xStar d lamStar).2
      { isKKTPoint := hKKT
        nonzero := hdNonzero
        exists_sequences := ⟨dSeq, delta,
          ⟨hdeltaPos, fun k ↦ by
              simpa [problem.feasibleSet_eq_setOf_mem] using hFeasibleSeq k,
            hZeroSeq, hDSeqTendsto, hdeltaTendsto⟩⟩ }

/-- Helper for Chapter13 Theorem 13.5.1: a nonzero direction tangent to both active squared
constraints already lies in the squared owner's linearized-null set, so the remaining blocker is
only the source-style upgrade from linearized-null to a usable sequential-null or exact-return
contradiction. -/
private theorem commonTangentLinearizedNull
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar w : StepVector n} {lambdaStar muStar : ℝ}
    (hxStar : dStar.ofLp ∈ cdtSquaredConstrainedProblem B g A c Δ ξ)
    (hConstraintGradients :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).HasConstraintGradientsAt dStar.ofLp)
    (hwNonzero : w ≠ 0)
    (hPair0 :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp w.ofLp 0 = 0)
    (hPair1 :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp w.ofLp 1 = 0) :
    w.ofLp ∈
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedNullConstraintDirections
        dStar.ofLp
        ![lambdaStar / 2, muStar / 2] := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hwLinearized : w.ofLp ∈ problem.linearizedFeasibleDirectionSet dStar.ofLp := by
    -- The two vanished pairings give a linearized feasible direction immediately.
    rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
    refine ⟨hxStar, hConstraintGradients.hasActiveConstraintGradientsAt, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · exact hPair0
      · exact hPair1
    · intro i hi
      fin_cases i
      · exact hPair0.ge
      · exact hPair1.ge
  -- Route correction: the active-set bookkeeping is no longer the blocker here. Once both
  -- pairings vanish, only the sequential-null witness construction remains open.
  rw [problem.mem_linearizedNullConstraintDirections_iff]
  refine ⟨hwLinearized, ?_, ?_⟩
  · intro hwZero
    exact hwNonzero (by simpa using hwZero)
  · intro i hi
    fin_cases i
    · exact hPair0
    · exact hPair1

/-- Helper for Chapter13 Theorem 13.5.1: `linearizedConstraintPairing` is linear in the
direction variable. -/
private theorem linearizedConstraintPairing_add_smul
    {E I : Set (Fin m)} (problem : ConstrainedOptimizationProblem n m E I)
    (xStar u w : Fin n → ℝ) (i : Fin m) (a : ℝ) :
    problem.linearizedConstraintPairing xStar (u + a • w) i =
      problem.linearizedConstraintPairing xStar u i +
        a * problem.linearizedConstraintPairing xStar w i := by
  simp [ConstrainedOptimizationProblem.linearizedConstraintPairing_eq, map_add, map_smul,
    smul_eq_mul, mul_comm]

/-- Helper for Chapter13 Theorem 13.5.1: an active trust boundary becomes strictly inward along
the displacement from `dStar` to a strictly feasible squared-owner point. -/
private theorem cdtSquaredConstraintZero_pairing_pos_of_active_displacement
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {xInt : Fin n → ℝ}
    (hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0)
    (hStrict0 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt) :
    0 <
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp
        (WithLp.toLp 2 xInt - dStar).ofLp
        0 := by
  simpa [WithLp.toLp_ofLp 2 dStar] using
    cdtSquaredConstraintZero_pairing_pos_of_active_of_strictFeasible
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (xStar := dStar.ofLp) (xInt := xInt) hTrustActiveSq hStrict0

/-- Helper for Chapter13 Theorem 13.5.1: an active residual boundary becomes strictly inward
along the displacement from `dStar` to a strictly feasible squared-owner point. -/
private theorem cdtSquaredConstraintOne_pairing_pos_of_active_displacement
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {xInt : Fin n → ℝ}
    (hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0)
    (hStrict1 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt) :
    0 <
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp
        (WithLp.toLp 2 xInt - dStar).ofLp
        1 := by
  simpa [WithLp.toLp_ofLp 2 dStar] using
    cdtSquaredConstraintOne_pairing_pos_of_active_of_strictFeasible
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (xStar := dStar.ofLp) (xInt := xInt) hResidualActiveSq hStrict1

/-- Helper for Chapter13 Theorem 13.5.1: when both squared CDT constraints are active and the
two active gradients `-2 • dStar` and `-2 • A (c + Aᵀ dStar)` are noncollinear, the squared
owner satisfies LICQ at `dStar.ofLp`. -/
private theorem cdtSquaredLicqAt_of_activeNoncollinear
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n}
    (hConstraintGradients :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).HasConstraintGradientsAt dStar.ofLp)
    (hdStarNonzero : dStar ≠ 0)
    (hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0)
    (hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0)
    (hNoncollinear :
      ¬ ∃ eta : ℝ,
        Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = eta • dStar) :
    (cdtSquaredConstrainedProblem B g A c Δ ξ).LicqAt dStar.ofLp := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hZeroActive : (0 : Fin 2) ∈ problem.activeConstraintIndexSet dStar.ofLp := by
    have hZeroIneq : (0 : Fin 2) ∈ problem.ineqIndices := by
      change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
      simp [cdtSquaredProblem]
    exact
      (problem.mem_activeConstraintIndexSet_iff dStar.ofLp 0).2 <|
        Or.inr ((problem.mem_activeIneqIndexSet_iff dStar.ofLp 0).2 ⟨hZeroIneq, hTrustActiveSq⟩)
  have hOneActive : (1 : Fin 2) ∈ problem.activeConstraintIndexSet dStar.ofLp := by
    have hOneIneq : (1 : Fin 2) ∈ problem.ineqIndices := by
      change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (1 : Fin 2).1
      simp [cdtSquaredProblem]
    exact
      (problem.mem_activeConstraintIndexSet_iff dStar.ofLp 1).2 <|
        Or.inr ((problem.mem_activeIneqIndexSet_iff dStar.ofLp 1).2 ⟨hOneIneq, hResidualActiveSq⟩)
  have hActiveUniv : problem.activeConstraintIndexSet dStar.ofLp = Set.univ := by
    ext i
    fin_cases i
    · simp [hZeroActive]
    · simp [hOneActive]
  have hResidualImageNonzero :
      Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) ≠ 0 := by
    intro hZero
    exact hNoncollinear ⟨0, by simpa [hZero]⟩
  refine
    { hasActiveConstraintGradientsAt := hConstraintGradients.hasActiveConstraintGradientsAt
      linearIndepOn := ?_ }
  rw [hActiveUniv, linearIndepOn_univ_iff]
  let f : Fin 2 → StepVector n :=
    fun i ↦ gradient (problem.euclideanConstraint i) dStar
  rw [linearIndependent_fin2]
  constructor
  · simpa [f, problem, cdtSquaredConstraintOne_gradient] using
      smul_ne_zero (show (-2 : ℝ) ≠ 0 by norm_num) hResidualImageNonzero
  · intro a
    intro haEq
    have hEq' : a • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = dStar := by
      have hRaw :
          a • (-(2 : ℝ) • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) =
            -(2 : ℝ) • dStar := by
        simpa [f, problem, cdtSquaredConstraintZero_gradient, cdtSquaredConstraintOne_gradient] using
          haEq
      have hHalf :=
        congrArg (fun z : StepVector n ↦ ((1 : ℝ) / 2) • z) hRaw
      have hNeg :
          (-a) • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = -dStar := by
        simpa [smul_smul, mul_assoc, mul_comm, mul_left_comm] using hHalf
      have hNegated := congrArg Neg.neg hNeg
      simpa using hNegated
    have haNonzero : a ≠ 0 := by
      intro haZero
      have hZero : 0 = dStar := by
        simpa [haZero] using hEq'
      exact hdStarNonzero hZero.symm
    have hCollinear :
        ∃ eta : ℝ, Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = eta • dStar := by
      refine ⟨a⁻¹, ?_⟩
      calc
        Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)
            = a⁻¹ • (a • Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar)) := by
                simp [haNonzero]
        _ = a⁻¹ • dStar := by rw [hEq']
    exact hNoncollinear hCollinear

/-- Helper for Chapter13 Theorem 13.5.1: if only the residual constraint is active at `dStar`,
two negative eigenvalues of the shifted Hessian produce a feasible residual-preserving descent
step, contradicting the CDT global minimum. -/
private theorem residualActiveOneActive_noTwoNegativeEigenvalues
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm) (hDeltaPos : 0 < Δ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hH : (cdtShiftedHessian B A lambdaStar muStar).IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0)
    (xInt : Fin n → ℝ)
    (hStrict1 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hTrustNotActive : ¬ ‖dStar‖ = Δ) :
    False := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  let yStar : StepVector n := Matrix.toEuclideanLin A rStar
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hξ : 0 ≤ ξ := by
    have hResidualLe :
        ‖cdtConstraintResidual c A dStar‖ ≤ ξ :=
      (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1 |>.2
    nlinarith [norm_nonneg (cdtConstraintResidual c A dStar), hResidualLe]
  have hxStar : dStar.ofLp ∈ problem := by
    change dStar.ofLp ∈ (cdtSquaredProblem B g A c Δ ξ).feasibleSet
    exact
      (mem_cdtSquaredProblem_iff (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp).2 <|
        (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          hDeltaPos.le hξ dStar.ofLp).2
          hSolutionData.1
  have hTrustLe : ‖dStar‖ ≤ Δ :=
    (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1 |>.1
  have hTrustLt : ‖dStar‖ < Δ := lt_of_le_of_ne hTrustLe hTrustNotActive
  have hLambdaZero : lambdaStar = 0 := by
    nlinarith [hOptimality.trustRegionComplementarity, hTrustLt]
  have hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 := by
    rw [cdtSquaredProblem_constraint_one]
    nlinarith [hResidualActive]
  have hTrustSqPos :
      0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp := by
    rw [cdtSquaredProblem_constraint_zero]
    nlinarith [norm_nonneg dStar, hTrustLt]
  have hZeroIneq : (0 : Fin 2) ∈ problem.ineqIndices := by
    change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
    simp [cdtSquaredProblem]
  have hZeroNotActive :
      (0 : Fin 2) ∉ problem.activeConstraintIndexSet dStar.ofLp := by
    intro hActive
    rcases (problem.mem_activeConstraintIndexSet_iff dStar.ofLp 0).1 hActive with hEq | hIneq
    · change (0 : Fin 2).1 < (cdtSquaredProblem B g A c Δ ξ).eqCount at hEq
      simp [cdtSquaredProblem] at hEq
    · have hZero : problem.constraint 0 dStar.ofLp = 0 :=
        (problem.mem_activeIneqIndexSet_iff dStar.ofLp 0).1 hIneq |>.2
      exact hTrustSqPos.ne' hZero
  have hPairingAddSmul :
      ∀ (i : Fin 2) (u w : Fin n → ℝ) (a : ℝ),
        problem.linearizedConstraintPairing dStar.ofLp (u + a • w) i =
          problem.linearizedConstraintPairing dStar.ofLp u i +
            a * problem.linearizedConstraintPairing dStar.ofLp w i := by
    intro i u w a
    rw [problem.linearizedConstraintPairing_eq]
    simp [mul_comm, mul_left_comm, mul_assoc]
  obtain ⟨a, b, hab, hOrth, hNeg⟩ :=
    existsNegativeEigenplaneCombination_orthogonalTo hH hij yStar hiNeg hjNeg
  let w : StepVector n := a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j
  have hNegW :
      inner ℝ w
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0 := by
    simpa [w] using hNeg
  have hPairWZero :
      problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 = 0 := by
    rw [cdtSquaredConstraintOne_linearizedPairing]
    have hAdj := _root_.inner_toEuclideanLin_eq_inner_transpose A rStar w
    nlinarith [hAdj, hOrth]
  let aw : ConstraintVector m := Matrix.toEuclideanLin A.transpose w
  by_cases hKernel : aw = 0
  · -- The residual constraint stays exactly active along the fixed ray when `Aᵀ w = 0`.
    have hSeg0 :=
      problem.inactiveIneq_nonneg_on_small_segment
        dStar.ofLp w.ofLp hxStar
        (cdtSquaredConstrainedProblem_hasConstraintGradientsAt
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp)
        hZeroIneq
        hZeroNotActive
    rcases hSeg0 with ⟨δ, hδPos, hδProp⟩
    have hδMem : δ ∈ Set.Icc (0 : ℝ) δ := ⟨hδPos.le, le_rfl⟩
    have hConstraint0Nonneg :
        0 ≤ problem.constraint 0 (dStar.ofLp + δ • w.ofLp) := hδProp δ hδMem
    have hConstraint1Eq :
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp = 0 := by
      have hRay :=
        cdtSquaredConstraintOne_ray_eq
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          dStar.ofLp w.ofLp δ
      have hAdd : dStar.ofLp + δ • w.ofLp = (dStar + δ • w).ofLp := by
        ext l
        simp
      have hAw : Matrix.toEuclideanLin A.transpose (WithLp.toLp 2 w.ofLp) = aw := by
        simp [aw]
      calc
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp
            =
              (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp +
                δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 -
                  δ ^ (2 : ℕ) * ‖aw‖ ^ (2 : ℕ) := by
                    rw [← hAdd]
                    simpa [hAw] using hRay
        _ = 0 := by
              rw [hResidualActiveSq, hPairWZero, hKernel, norm_zero]
              ring
    have hStepFeasible : dStar + δ • w ∈ cdtFeasibleSet Δ ξ c A := by
      rw [mem_cdtFeasibleSet_iff]
      constructor
      · have hTrustNonneg :
            0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • w).ofLp := by
          change 0 ≤ problem.constraint 0 ((dStar + δ • w).ofLp)
          simpa using hConstraint0Nonneg
        rw [cdtSquaredProblem_constraint_zero] at hTrustNonneg
        nlinarith
      · rw [cdtSquaredProblem_constraint_one] at hConstraint1Eq
        nlinarith [norm_nonneg (cdtConstraintResidual c A (dStar + δ • w)), hξ, hConstraint1Eq]
    have hScaledNeg :
        inner ℝ (δ • w)
          (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (δ • w)) < 0 := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hδSqPos : 0 < δ ^ (2 : ℕ) := by positivity
      nlinarith [hNegW, hδSqPos]
    have hObjectiveDiff :=
      shiftedObjectiveDifference_eq_constraintCorrections
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
        hB hOptimality (δ • w)
    have hObjectiveLt :
        cdtObjective B g (dStar + δ • w) < cdtObjective B g dStar := by
      rw [hLambdaZero, hConstraint1Eq, hResidualActiveSq] at hObjectiveDiff
      have hObjectiveEq :
          cdtObjective B g (dStar + δ • w) - cdtObjective B g dStar =
            ((1 : ℝ) / 2) *
              inner ℝ (δ • w)
                (Matrix.toEuclideanLin (cdtShiftedHessian B A 0 muStar) (δ • w)) := by
        have hObjectiveEq' := hObjectiveDiff
        ring_nf at hObjectiveEq'
        simpa [mul_comm, mul_left_comm, mul_assoc] using hObjectiveEq'
      have hScaledNegZero :
          inner ℝ (δ • w)
            (Matrix.toEuclideanLin (cdtShiftedHessian B A 0 muStar) (δ • w)) < 0 := by
        simpa [hLambdaZero] using hScaledNeg
      have hHalfNeg :
          ((1 : ℝ) / 2) *
            inner ℝ (δ • w)
              (Matrix.toEuclideanLin (cdtShiftedHessian B A 0 muStar) (δ • w)) < 0 := by
        have hHalfPos : 0 < (1 : ℝ) / 2 := by norm_num
        nlinarith
      have hDiffNeg :
          cdtObjective B g (dStar + δ • w) - cdtObjective B g dStar < 0 := by
        rw [hObjectiveEq]
        exact hHalfNeg
      exact sub_lt_zero.mp hDiffNeg
    have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + δ • w) hStepFeasible
    exact (not_lt_of_ge hMin) hObjectiveLt
  · -- Otherwise perturb `w` by the strict interior direction and return exactly to the residual
    -- boundary.
    let u : StepVector n := WithLp.toLp 2 xInt - dStar
    let pairU : ℝ := problem.linearizedConstraintPairing dStar.ofLp u.ofLp 1
    have hPairUPos : 0 < pairU := by
      dsimp [pairU, u]
      simpa [WithLp.toLp_ofLp 2 dStar] using
        cdtSquaredConstraintOne_pairing_pos_of_active_of_strictFeasible
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (xStar := dStar.ofLp) (xInt := xInt) hResidualActiveSq hStrict1
    let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let dSeq : ℕ → StepVector n := fun k ↦ w + ε k • u
    have hDSeqTendsto : Filter.Tendsto dSeq Filter.atTop (nhds w) := by
      have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hSmul :
          Filter.Tendsto (fun k ↦ ε k • u) Filter.atTop (nhds ((0 : ℝ) • u)) := by
        exact hEps.smul tendsto_const_nhds
      simpa [dSeq, zero_smul] using (tendsto_const_nhds.add hSmul)
    have hPairSeq : ∀ k, problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1 = ε k * pairU := by
      intro k
      rw [show (dSeq k).ofLp = w.ofLp + ε k • u.ofLp by simp [dSeq]]
      rw [hPairingAddSmul 1 w.ofLp u.ofLp (ε k), hPairWZero]
      simp [pairU]
    have hPairSeqPos :
        ∀ k, 0 < problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1 := by
      intro k
      rw [hPairSeq]
      have hEpsPos : 0 < ε k := by positivity
      exact mul_pos hEpsPos hPairUPos
    let delta : ℕ → ℝ := fun k ↦
      problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1 /
        ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ)
    have hNumTendsto :
        Filter.Tendsto
          (fun k ↦ problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1)
          Filter.atTop
          (nhds 0) := by
      have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hMul : Filter.Tendsto (fun k ↦ ε k * pairU) Filter.atTop (nhds (0 * pairU)) := by
        exact hEps.mul tendsto_const_nhds
      have hEqFun :
          (fun k ↦ problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1) =
            fun k ↦ ε k * pairU := by
        funext k
        exact hPairSeq k
      rw [hEqFun]
      simpa using hMul
    have hDenomTendsto :
        Filter.Tendsto
          (fun k ↦ ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ))
          Filter.atTop
          (nhds (‖aw‖ ^ (2 : ℕ))) := by
      have hCont :
          Continuous fun z : StepVector n ↦ ‖Matrix.toEuclideanLin A.transpose z‖ ^ (2 : ℕ) :=
        (continuous_norm.pow 2).comp
          ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)).continuous)
      have hAwEq : aw = Matrix.toEuclideanLin A.transpose w := rfl
      change
        Filter.Tendsto
          ((fun z : StepVector n ↦ ‖Matrix.toEuclideanLin A.transpose z‖ ^ (2 : ℕ)) ∘ dSeq)
          Filter.atTop
          (nhds (‖aw‖ ^ (2 : ℕ)))
      simpa [hAwEq] using (hCont.tendsto w).comp hDSeqTendsto
    have hAwNormSqPos : 0 < ‖aw‖ ^ (2 : ℕ) := by
      have hAwNormPos : 0 < ‖aw‖ := by
        exact norm_pos_iff.mpr hKernel
      positivity
    have hDeltaTendsto : Filter.Tendsto delta Filter.atTop (nhds (0 : ℝ)) := by
      have hDiv :
          Filter.Tendsto
            (fun k ↦
              problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1 /
                ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ))
            Filter.atTop
            (nhds (0 / (‖aw‖ ^ (2 : ℕ)))) := by
        exact hNumTendsto.div hDenomTendsto hAwNormSqPos.ne'
      simpa [delta] using hDiv
    let step : ℕ → StepVector n := fun k ↦ delta k • dSeq k
    have hStepTendsto : Filter.Tendsto step Filter.atTop (nhds (0 : StepVector n)) := by
      have hSmul :
          Filter.Tendsto (fun k ↦ delta k • dSeq k) Filter.atTop (nhds ((0 : ℝ) • w)) := by
        exact hDeltaTendsto.smul hDSeqTendsto
      simpa [step, zero_smul] using hSmul
    have hPointTendsto :
        Filter.Tendsto (fun k ↦ dStar + step k) Filter.atTop (nhds dStar) := by
      simpa [step] using (tendsto_const_nhds.add hStepTendsto)
    have hConstraint0Tendsto :
        Filter.Tendsto
          (fun k ↦ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + step k).ofLp)
          Filter.atTop
          (nhds ((cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp)) := by
      have hCont :
          Continuous fun z : StepVector n ↦ (cdtSquaredProblem B g A c Δ ξ).constraint 0 z.ofLp :=
        continuous_const.sub (continuous_norm.pow 2)
      change
        Filter.Tendsto
          ((fun z : StepVector n ↦
            (cdtSquaredProblem B g A c Δ ξ).constraint 0 z.ofLp) ∘ fun k ↦ dStar + step k)
          Filter.atTop
          (nhds ((cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp))
      simpa [Function.comp] using (hCont.tendsto dStar).comp hPointTendsto
    have hConstraint0Eventually :
        ∀ᶠ k in Filter.atTop,
          0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + step k).ofLp := by
      exact hConstraint0Tendsto.eventually (Ioi_mem_nhds hTrustSqPos)
    let quad : StepVector n → ℝ := fun z ↦
      inner ℝ z (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) z)
    have hQuadTendsto :
        Filter.Tendsto (fun k ↦ quad (dSeq k)) Filter.atTop (nhds (quad w)) := by
      have hQuadCont : Continuous quad :=
        continuous_id.inner
          ((LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar))).continuous)
      change Filter.Tendsto (quad ∘ dSeq) Filter.atTop (nhds (quad w))
      exact (hQuadCont.tendsto w).comp hDSeqTendsto
    have hNegEventually : ∀ᶠ k in Filter.atTop, quad (dSeq k) < 0 := by
      simpa [quad, w] using hQuadTendsto.eventually (Iio_mem_nhds hNegW)
    have hDenomEventually : ∀ᶠ k in Filter.atTop, 0 < ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ) := by
      exact hDenomTendsto.eventually (Ioi_mem_nhds hAwNormSqPos)
    have hConstraint1Eq :
        ∀ {k},
          0 < ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ) →
            (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + step k).ofLp = 0 := by
      intro k hkDenomPos
      calc
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + step k).ofLp
            =
              (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp +
                delta k *
                  problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 1 -
                    delta k ^ (2 : ℕ) *
                      ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ) := by
                        simpa [step, dSeq, delta, WithLp.toLp_ofLp 2 dStar] using
                          cdtSquaredConstraintOne_ray_eq
                            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
                            dStar.ofLp (dSeq k).ofLp (delta k)
        _ = 0 := by
              have hkDenomNe :
                  ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ) ≠ 0 := ne_of_gt hkDenomPos
              rw [hResidualActiveSq]
              dsimp [delta]
              field_simp [hkDenomNe]
              ring
    have hEventually :
        ∀ᶠ k in Filter.atTop,
          0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + step k).ofLp ∧
            0 < ‖Matrix.toEuclideanLin A.transpose (dSeq k)‖ ^ (2 : ℕ) ∧
            quad (dSeq k) < 0 := by
      exact hConstraint0Eventually.and (hDenomEventually.and hNegEventually)
    rcases Filter.mem_atTop_sets.mp hEventually with ⟨k, hkTail⟩
    have hkAll := hkTail k le_rfl
    rcases hkAll with ⟨hkTrust, hkDenomPos, hkNeg⟩
    have hConstraint1Eqk :
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + step k).ofLp = 0 :=
      hConstraint1Eq hkDenomPos
    have hStepFeasible : dStar + step k ∈ cdtFeasibleSet Δ ξ c A := by
      rw [mem_cdtFeasibleSet_iff]
      constructor
      · rw [cdtSquaredProblem_constraint_zero] at hkTrust
        nlinarith [norm_nonneg (dStar + step k), hDeltaPos]
      · rw [cdtSquaredProblem_constraint_one] at hConstraint1Eqk
        nlinarith [norm_nonneg (cdtConstraintResidual c A (dStar + step k)), hξ, hConstraint1Eqk]
    have hScaledNeg :
        inner ℝ (step k)
          (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (step k)) < 0 := by
      dsimp [step, quad] at hkNeg ⊢
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hDeltaSqPos : 0 < delta k ^ (2 : ℕ) := by
        dsimp [delta]
        exact sq_pos_of_pos (div_pos (hPairSeqPos k) hkDenomPos)
      nlinarith
    have hObjectiveDiff :=
      shiftedObjectiveDifference_eq_constraintCorrections
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
        hB hOptimality (step k)
    have hObjectiveLt :
        cdtObjective B g (dStar + step k) < cdtObjective B g dStar := by
      rw [hLambdaZero, hConstraint1Eqk, hResidualActiveSq] at hObjectiveDiff
      have hObjectiveEq :
          cdtObjective B g (dStar + step k) - cdtObjective B g dStar =
            ((1 : ℝ) / 2) *
              inner ℝ (step k)
                (Matrix.toEuclideanLin (cdtShiftedHessian B A 0 muStar) (step k)) := by
        have hObjectiveEq' := hObjectiveDiff
        ring_nf at hObjectiveEq'
        simpa [mul_comm, mul_left_comm, mul_assoc] using hObjectiveEq'
      have hScaledNegZero :
          inner ℝ (step k)
            (Matrix.toEuclideanLin (cdtShiftedHessian B A 0 muStar) (step k)) < 0 := by
        simpa [hLambdaZero] using hScaledNeg
      have hHalfNeg :
          ((1 : ℝ) / 2) *
            inner ℝ (step k)
              (Matrix.toEuclideanLin (cdtShiftedHessian B A 0 muStar) (step k)) < 0 := by
        have hHalfPos : 0 < (1 : ℝ) / 2 := by norm_num
        nlinarith
      have hDiffNeg :
          cdtObjective B g (dStar + step k) - cdtObjective B g dStar < 0 := by
        rw [hObjectiveEq]
        exact hHalfNeg
      exact sub_lt_zero.mp hDiffNeg
    have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + step k) hStepFeasible
    exact (not_lt_of_ge hMin) hObjectiveLt

/-- Helper for Chapter13 Theorem 13.5.1: an exact negative step that returns both squared
constraints to the active boundary contradicts the CDT global minimum immediately via the
shifted-objective correction formula. -/
private theorem false_of_bothActiveExactNegativeStep
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar v : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm) (hDeltaPos : 0 < Δ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hConstraint0 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp = 0)
    (hConstraint1 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp = 0)
    (hNeg :
      inner ℝ v
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0) :
    False := by
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hξ : 0 ≤ ξ := by
    rw [← hResidualActive]
    exact norm_nonneg rStar
  have hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 := by
    -- Rewrite the active trust-region boundary in the squared owner.
    rw [cdtSquaredProblem_constraint_zero]
    nlinarith [hTrustActive]
  have hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 := by
    -- Rewrite the active residual boundary in the squared owner.
    rw [cdtSquaredProblem_constraint_one]
    nlinarith [hResidualActive]
  have hStepFeasible : dStar + v ∈ cdtFeasibleSet Δ ξ c A := by
    rw [mem_cdtFeasibleSet_iff]
    constructor
    · rw [cdtSquaredProblem_constraint_zero] at hConstraint0
      nlinarith [norm_nonneg (dStar + v), hDeltaPos]
    · rw [cdtSquaredProblem_constraint_one] at hConstraint1
      nlinarith [norm_nonneg (cdtConstraintResidual c A (dStar + v)), hξ, hConstraint1]
  have hObjectiveDiff :=
    shiftedObjectiveDifference_eq_constraintCorrections
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hB hOptimality v
  have hObjectiveLt :
      cdtObjective B g (dStar + v) < cdtObjective B g dStar := by
    rw [hConstraint0, hConstraint1, hTrustActiveSq, hResidualActiveSq] at hObjectiveDiff
    have hObjectiveEq :
        cdtObjective B g (dStar + v) - cdtObjective B g dStar =
          ((1 : ℝ) / 2) *
            inner ℝ v
              (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) := by
      have hObjectiveEq' := hObjectiveDiff
      ring_nf at hObjectiveEq'
      simpa [mul_comm, mul_left_comm, mul_assoc] using hObjectiveEq'
    have hHalfNeg :
        ((1 : ℝ) / 2) *
          inner ℝ v
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
      have hHalfPos : 0 < (1 : ℝ) / 2 := by norm_num
      nlinarith
    have hDiffNeg :
        cdtObjective B g (dStar + v) - cdtObjective B g dStar < 0 := by
      rw [hObjectiveEq]
      exact hHalfNeg
    exact sub_lt_zero.mp hDiffNeg
  have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + v) hStepFeasible
  exact (not_lt_of_ge hMin) hObjectiveLt

/-- Helper for Chapter13 Theorem 13.5.1: if the residual multiplier vanishes, then an exact
trust-boundary negative step already contradicts global optimality as soon as the step is
otherwise feasible. -/
private theorem false_of_residualZeroExactTrustNegativeStep
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar v : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hTrustActive : ‖dStar‖ = Δ)
    (hMuZero : muStar = 0)
    (hConstraint0 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp = 0)
    (hStepFeasible : dStar + v ∈ cdtFeasibleSet Δ ξ c A)
    (hNeg :
      inner ℝ v
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0) :
    False := by
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 := by
    -- Rewrite the active trust boundary once before using the shifted-objective identity.
    rw [cdtSquaredProblem_constraint_zero]
    simp [hTrustActive]
  have hObjectiveDiff :=
    shiftedObjectiveDifference_eq_constraintCorrections
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hB hOptimality v
  have hObjectiveLt :
      cdtObjective B g (dStar + v) < cdtObjective B g dStar := by
    -- With `muStar = 0`, only the exact trust-boundary term survives and it also vanishes.
    rw [hMuZero, hConstraint0, hTrustActiveSq] at hObjectiveDiff
    have hObjectiveEq :
        cdtObjective B g (dStar + v) - cdtObjective B g dStar =
          ((1 : ℝ) / 2) *
            inner ℝ v
              (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) := by
      have hObjectiveEq' := hObjectiveDiff
      ring_nf at hObjectiveEq'
      simpa [hMuZero, mul_comm, mul_left_comm, mul_assoc] using hObjectiveEq'
    have hHalfNeg :
        ((1 : ℝ) / 2) *
          inner ℝ v
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
      have hHalfPos : 0 < (1 : ℝ) / 2 := by
        norm_num
      nlinarith
    linarith
  have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + v) hStepFeasible
  exact (not_lt_of_ge hMin) hObjectiveLt

/-- Helper for Chapter13 Theorem 13.5.1: if the trust-region multiplier vanishes, then an exact
residual-boundary negative step already contradicts global optimality as soon as the step is
otherwise feasible. -/
private theorem false_of_trustZeroExactResidualNegativeStep
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar v : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hLambdaZero : lambdaStar = 0)
    (hConstraint1 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp = 0)
    (hStepFeasible : dStar + v ∈ cdtFeasibleSet Δ ξ c A)
    (hNeg :
      inner ℝ v
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0) :
    False := by
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 := by
    -- Rewrite the active residual boundary once before using the shifted-objective identity.
    rw [cdtSquaredProblem_constraint_one]
    simp [hResidualActive]
  have hObjectiveDiff :=
    shiftedObjectiveDifference_eq_constraintCorrections
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hB hOptimality v
  have hObjectiveLt :
      cdtObjective B g (dStar + v) < cdtObjective B g dStar := by
    -- With `lambdaStar = 0`, only the exact residual-boundary term survives and it vanishes.
    rw [hLambdaZero, hConstraint1, hResidualActiveSq] at hObjectiveDiff
    have hObjectiveEq :
        cdtObjective B g (dStar + v) - cdtObjective B g dStar =
          ((1 : ℝ) / 2) *
            inner ℝ v
              (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) := by
      have hObjectiveEq' := hObjectiveDiff
      ring_nf at hObjectiveEq'
      simpa [hLambdaZero, mul_comm, mul_left_comm, mul_assoc] using hObjectiveEq'
    have hHalfNeg :
        ((1 : ℝ) / 2) *
          inner ℝ v
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
      have hHalfPos : 0 < (1 : ℝ) / 2 := by
        norm_num
      nlinarith
    linarith
  have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + v) hStepFeasible
  exact (not_lt_of_ge hMin) hObjectiveLt

/-- Helper for Chapter13 Theorem 13.5.1: the negative eigenspace plane contains one direction
tangent to the trust boundary and another direction tangent to the residual boundary, and both
directions still carry negative shifted-Hessian quadratic value. -/
private theorem bothActiveTangentialNegativeDirections
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hH : (cdtShiftedHessian B A lambdaStar muStar).IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0) :
    ∃ wTrust wResidual : StepVector n,
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp wTrust.ofLp 0 = 0 ∧
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
            dStar.ofLp wResidual.ofLp 1 = 0 ∧
          inner ℝ wTrust
              (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wTrust) < 0 ∧
            inner ℝ wResidual
                (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wResidual) < 0 :=
    by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  let yStar : StepVector n := Matrix.toEuclideanLin A rStar
  obtain ⟨aTrust, bTrust, _hTrustCoeff, hTrustOrth, hTrustNeg⟩ :=
    existsNegativeEigenplaneCombination_orthogonalTo hH hij dStar hiNeg hjNeg
  obtain ⟨aResidual, bResidual, _hResidualCoeff, hResidualOrth, hResidualNeg⟩ :=
    existsNegativeEigenplaneCombination_orthogonalTo hH hij yStar hiNeg hjNeg
  let wTrust : StepVector n :=
    aTrust • hH.eigenvectorBasis i + bTrust • hH.eigenvectorBasis j
  let wResidual : StepVector n :=
    aResidual • hH.eigenvectorBasis i + bResidual • hH.eigenvectorBasis j
  have hTrustPair :
      problem.linearizedConstraintPairing dStar.ofLp wTrust.ofLp 0 = 0 := by
    -- The trust-tangent endpoint is orthogonal to `dStar`, so its trust linearized pairing
    -- vanishes.
    rw [cdtSquaredConstraintZero_linearizedPairing]
    nlinarith [hTrustOrth]
  have hResidualPair :
      problem.linearizedConstraintPairing dStar.ofLp wResidual.ofLp 1 = 0 := by
    -- The residual-tangent endpoint is orthogonal to `yStar = A (c + Aᵀ dStar)`, so its
    -- residual linearized pairing vanishes.
    rw [cdtSquaredConstraintOne_linearizedPairing]
    have hAdj := _root_.inner_toEuclideanLin_eq_inner_transpose A rStar wResidual
    nlinarith [hAdj, hResidualOrth]
  have hTrustNeg' :
      inner ℝ wTrust
          (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wTrust) < 0 := by
    simpa [wTrust] using hTrustNeg
  have hResidualNeg' :
      inner ℝ wResidual
          (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wResidual) < 0 := by
    simpa [wResidual] using hResidualNeg
  exact ⟨wTrust, wResidual, hTrustPair, hResidualPair, hTrustNeg', hResidualNeg'⟩

/-- Helper for Chapter13 Theorem 13.5.1: flipping the tangential negative directions if needed
puts the two off-diagonal linearized pairings into nonnegative normal form without changing the
vanishing tangential pairing or the strict negativity of the shifted-Hessian quadratic. -/
private theorem bothActiveTangentialDirections_signNormalized
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    {wTrust wResidual : StepVector n}
    (hTrustPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp wTrust.ofLp 0 = 0)
    (hResidualPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp wResidual.ofLp 1 = 0)
    (hNegTrust :
      inner ℝ wTrust
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wTrust) < 0)
    (hNegResidual :
      inner ℝ wResidual
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wResidual) < 0) :
    ∃ uTrust uResidual : StepVector n,
      (uTrust = wTrust ∨ uTrust = -wTrust) ∧
        (uResidual = wResidual ∨ uResidual = -wResidual) ∧
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
            dStar.ofLp uTrust.ofLp 0 = 0 ∧
          (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
              dStar.ofLp uResidual.ofLp 1 = 0 ∧
            0 ≤
              (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
                dStar.ofLp uTrust.ofLp 1 ∧
              0 ≤
                (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
                  dStar.ofLp uResidual.ofLp 0 ∧
                inner ℝ uTrust
                    (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) uTrust) <
                  0 ∧
                  inner ℝ uResidual
                      (Matrix.toEuclideanLin
                        (cdtShiftedHessian B A lambdaStar muStar) uResidual) <
                    0 := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hPairingSmul :
      ∀ (k : Fin 2) (w : Fin n → ℝ) (a : ℝ),
        problem.linearizedConstraintPairing dStar.ofLp (a • w) k =
          a * problem.linearizedConstraintPairing dStar.ofLp w k := by
    intro k w a
    -- The linearized pairing is linear in its direction argument, so sign flips are harmless.
    rw [problem.linearizedConstraintPairing_eq]
    simp [mul_comm, mul_left_comm, mul_assoc]
  let pairTrust : ℝ := problem.linearizedConstraintPairing dStar.ofLp wTrust.ofLp 1
  let pairResidual : ℝ := problem.linearizedConstraintPairing dStar.ofLp wResidual.ofLp 0
  let uTrust : StepVector n := if 0 ≤ pairTrust then wTrust else -wTrust
  let uResidual : StepVector n := if 0 ≤ pairResidual then wResidual else -wResidual
  refine ⟨uTrust, uResidual, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Record explicitly that the normalized trust direction is just a sign choice.
    by_cases hPairTrust : 0 ≤ pairTrust
    · left
      simp [uTrust, hPairTrust]
    · right
      simp [uTrust, hPairTrust]
  · -- Record explicitly that the normalized residual direction is just a sign choice.
    by_cases hPairResidual : 0 ≤ pairResidual
    · left
      simp [uResidual, hPairResidual]
    · right
      simp [uResidual, hPairResidual]
  · -- The trust-tangential zero pairing survives the sign normalization unchanged.
    by_cases hPairTrust : 0 ≤ pairTrust
    · simpa [uTrust, hPairTrust] using hTrustPairZero
    · have hScaledZero :
        problem.linearizedConstraintPairing dStar.ofLp (-wTrust).ofLp 0 = 0 := by
        rw [show (-wTrust).ofLp = (-1 : ℝ) • wTrust.ofLp by
          ext l
          simp]
        rw [hPairingSmul 0 wTrust.ofLp (-1), hTrustPairZero]
        ring
      simpa [uTrust, hPairTrust] using hScaledZero
  · -- The residual-tangential zero pairing survives the sign normalization unchanged.
    by_cases hPairResidual : 0 ≤ pairResidual
    · simpa [uResidual, hPairResidual] using hResidualPairZero
    · have hScaledZero :
        problem.linearizedConstraintPairing dStar.ofLp (-wResidual).ofLp 1 = 0 := by
        rw [show (-wResidual).ofLp = (-1 : ℝ) • wResidual.ofLp by
          ext l
          simp]
        rw [hPairingSmul 1 wResidual.ofLp (-1), hResidualPairZero]
        ring
      simpa [uResidual, hPairResidual] using hScaledZero
  · -- Choose the trust direction sign so its residual pairing is nonnegative.
    by_cases hPairTrust : 0 ≤ pairTrust
    · simp [uTrust, hPairTrust, problem.linearizedConstraintPairing_eq]
      simpa [pairTrust] using hPairTrust
    · have hPairTrustLt : pairTrust < 0 := lt_of_not_ge hPairTrust
      have hScaledPair :
          problem.linearizedConstraintPairing dStar.ofLp (-wTrust).ofLp 1 = -pairTrust := by
        rw [show (-wTrust).ofLp = (-1 : ℝ) • wTrust.ofLp by
          ext l
          simp]
        rw [hPairingSmul 1 wTrust.ofLp (-1)]
        simpa [pairTrust]
      simp [uTrust, hPairTrust, problem.linearizedConstraintPairing_eq, hScaledPair]
      simpa [pairTrust] using hPairTrustLt.le
  · -- Choose the residual direction sign so its trust pairing is nonnegative.
    by_cases hPairResidual : 0 ≤ pairResidual
    · simp [uResidual, hPairResidual, problem.linearizedConstraintPairing_eq]
      simpa [pairResidual] using hPairResidual
    · have hPairResidualLt : pairResidual < 0 := lt_of_not_ge hPairResidual
      have hScaledPair :
          problem.linearizedConstraintPairing dStar.ofLp (-wResidual).ofLp 0 = -pairResidual := by
        rw [show (-wResidual).ofLp = (-1 : ℝ) • wResidual.ofLp by
          ext l
          simp]
        rw [hPairingSmul 0 wResidual.ofLp (-1)]
        simpa [pairResidual]
      simp [uResidual, hPairResidual, problem.linearizedConstraintPairing_eq, hScaledPair]
      simpa [pairResidual] using hPairResidualLt.le
  · -- Flipping the trust direction does not change the strict negativity of the quadratic value.
    by_cases hPairTrust : 0 ≤ pairTrust
    · simpa [uTrust, hPairTrust] using hNegTrust
    · simpa [uTrust, hPairTrust] using hNegTrust
  · -- Flipping the residual direction does not change the strict negativity of the quadratic value.
    by_cases hPairResidual : 0 ≤ pairResidual
    · simpa [uResidual, hPairResidual] using hNegResidual
    · simpa [uResidual, hPairResidual] using hNegResidual

/-- Helper for Chapter13 Theorem 13.5.1: after sign normalization, the two tangential negative
directions still lie in the same two-dimensional negative eigenspace, now with explicit
eigenplane coordinates that can be reused in the final mixed-direction branch. -/
private theorem signNormalizedTangentialDirections_eq_eigenplaneCombinations
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hH : (cdtShiftedHessian B A lambdaStar muStar).IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0) :
    ∃ aTrust bTrust aResidual bResidual : ℝ, ∃ uTrust uResidual : StepVector n,
      uTrust = aTrust • hH.eigenvectorBasis i + bTrust • hH.eigenvectorBasis j ∧
        uResidual = aResidual • hH.eigenvectorBasis i + bResidual • hH.eigenvectorBasis j ∧
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
            dStar.ofLp uTrust.ofLp 0 = 0 ∧
          (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
              dStar.ofLp uResidual.ofLp 1 = 0 ∧
            0 ≤
              (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
                dStar.ofLp uTrust.ofLp 1 ∧
              0 ≤
                (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
                  dStar.ofLp uResidual.ofLp 0 ∧
                inner ℝ uTrust
                    (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) uTrust) <
                  0 ∧
                  inner ℝ uResidual
                      (Matrix.toEuclideanLin
                        (cdtShiftedHessian B A lambdaStar muStar) uResidual) <
                    0 := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  let yStar : StepVector n := Matrix.toEuclideanLin A rStar
  obtain ⟨aTrust0, bTrust0, _hTrustNontrivial, hTrustOrth, hTrustNeg0⟩ :=
    existsNegativeEigenplaneCombination_orthogonalTo hH hij dStar hiNeg hjNeg
  obtain ⟨aResidual0, bResidual0, _hResidualNontrivial, hResidualOrth, hResidualNeg0⟩ :=
    existsNegativeEigenplaneCombination_orthogonalTo hH hij yStar hiNeg hjNeg
  let wTrust : StepVector n :=
    aTrust0 • hH.eigenvectorBasis i + bTrust0 • hH.eigenvectorBasis j
  let wResidual : StepVector n :=
    aResidual0 • hH.eigenvectorBasis i + bResidual0 • hH.eigenvectorBasis j
  have hTrustPairZero :
      problem.linearizedConstraintPairing dStar.ofLp wTrust.ofLp 0 = 0 := by
    -- The trust-tangent eigenplane endpoint is orthogonal to `dStar`.
    rw [cdtSquaredConstraintZero_linearizedPairing]
    nlinarith [hTrustOrth]
  have hResidualPairZero :
      problem.linearizedConstraintPairing dStar.ofLp wResidual.ofLp 1 = 0 := by
    -- The residual-tangent eigenplane endpoint is orthogonal to
    -- `A (c + Aᵀ dStar)`.
    rw [cdtSquaredConstraintOne_linearizedPairing]
    have hAdj := _root_.inner_toEuclideanLin_eq_inner_transpose A rStar wResidual
    nlinarith [hAdj, hResidualOrth]
  have hNegTrust0 :
      inner ℝ wTrust
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wTrust) < 0 := by
    simpa [wTrust] using hTrustNeg0
  have hNegResidual0 :
      inner ℝ wResidual
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) wResidual) < 0 := by
    simpa [wResidual] using hResidualNeg0
  obtain ⟨uTrust, uResidual, hTrustSign, hResidualSign, hTrustPairZero', hResidualPairZero',
      hResidualOnTrustNonneg, hTrustOnResidualNonneg, hNegTrust, hNegResidual⟩ :=
    bothActiveTangentialDirections_signNormalized
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hTrustPairZero hResidualPairZero hNegTrust0 hNegResidual0
  have hTrustCoeffs :
      ∃ aTrust bTrust : ℝ,
        uTrust = aTrust • hH.eigenvectorBasis i + bTrust • hH.eigenvectorBasis j := by
    rcases hTrustSign with rfl | rfl
    · exact ⟨aTrust0, bTrust0, by simp [wTrust]⟩
    · refine ⟨-aTrust0, -bTrust0, ?_⟩
      simp [wTrust, smul_add, smul_smul, add_comm, add_left_comm, add_assoc]
  have hResidualCoeffs :
      ∃ aResidual bResidual : ℝ,
        uResidual = aResidual • hH.eigenvectorBasis i + bResidual • hH.eigenvectorBasis j := by
    rcases hResidualSign with rfl | rfl
    · exact ⟨aResidual0, bResidual0, by simp [wResidual]⟩
    · refine ⟨-aResidual0, -bResidual0, ?_⟩
      simp [wResidual, smul_add, smul_smul, add_comm, add_left_comm, add_assoc]
  rcases hTrustCoeffs with ⟨aTrust, bTrust, hTrustCoeffs⟩
  rcases hResidualCoeffs with ⟨aResidual, bResidual, hResidualCoeffs⟩
  exact
    ⟨aTrust, bTrust, aResidual, bResidual, uTrust, uResidual, hTrustCoeffs, hResidualCoeffs,
      hTrustPairZero', hResidualPairZero', hResidualOnTrustNonneg, hTrustOnResidualNonneg,
      hNegTrust, hNegResidual⟩

/-- Helper for Chapter13 Theorem 13.5.1: if the residual-tangent negative endpoint already lies
in `ker Aᵀ`, then scaling that endpoint to the trust-boundary return time gives an exact
both-boundary negative step immediately. -/
private theorem exactNegativeStep_of_residualTangentEndpoint
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar w : StepVector n} {lambdaStar muStar : ℝ}
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hTrustPairPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp w.ofLp 0)
    (hResidualPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp w.ofLp 1 = 0)
    (hAwZero : Matrix.toEuclideanLin A.transpose w = 0)
    (hNeg :
      inner ℝ w
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0) :
    ∃ v : StepVector n,
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp = 0 ∧
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp = 0 ∧
          inner ℝ v
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 := by
    -- Rewrite the active trust boundary in the squared owner once before the ray calculation.
    rw [cdtSquaredProblem_constraint_zero]
    simp [hTrustActive]
  have hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 := by
    -- Rewrite the active residual boundary in the squared owner once before the ray calculation.
    rw [cdtSquaredProblem_constraint_one]
    simp [hResidualActive]
  have hWNonzero : w ≠ 0 := by
    -- Strict negativity of the quadratic value already rules out the zero vector.
    intro hw
    simpa [hw] using hNeg
  let δ : ℝ := problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 / ‖w‖ ^ (2 : ℕ)
  have hNormSqPos : 0 < ‖w‖ ^ (2 : ℕ) := by
    -- The trust return time divides by `‖w‖²`, which is positive for a nonzero endpoint.
    have hNormPos : 0 < ‖w‖ := norm_pos_iff.mpr hWNonzero
    positivity
  have hConstraint0 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • w).ofLp = 0 := by
    -- Choose `δ` so the trust-boundary ray formula vanishes exactly.
    calc
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • w).ofLp
          =
            (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp +
              δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 -
                δ ^ (2 : ℕ) * ‖w‖ ^ (2 : ℕ) := by
                  simpa [problem, δ, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 w] using
                    cdtSquaredConstraintZero_ray_eq
                      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
                      dStar.ofLp w.ofLp δ
      _ = 0 := by
            have hNormSqNe : ‖w‖ ^ (2 : ℕ) ≠ 0 := ne_of_gt hNormSqPos
            rw [hTrustActiveSq]
            dsimp [δ]
            field_simp [hNormSqNe]
            ring
  have hConstraint1 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp = 0 := by
    -- Because `Aᵀ w = 0`, the residual boundary stays exact along this chosen ray.
    calc
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp
          =
            (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp +
              δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 -
                δ ^ (2 : ℕ) * ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ) := by
                  simpa [problem, δ, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 w] using
                    cdtSquaredConstraintOne_ray_eq
                      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
                      dStar.ofLp w.ofLp δ
      _ = 0 := by
            rw [hResidualActiveSq, hResidualPairZero, hAwZero, norm_zero]
            ring
  have hδSqPos : 0 < δ ^ (2 : ℕ) := by
    -- The returned step is nontrivial because the trust pairing is strictly positive.
    have hδPos : 0 < δ := by
      dsimp [δ]
      exact div_pos hTrustPairPos hNormSqPos
    positivity
  have hNegScaled :
      inner ℝ (δ • w)
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (δ • w)) < 0 := by
    -- The shifted quadratic scales by `δ²`, so negativity survives the exact boundary return.
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    nlinarith [hNeg, hδSqPos]
  exact ⟨δ • w, hConstraint0, hConstraint1, hNegScaled⟩

/-- Helper for Chapter13 Theorem 13.5.1: a direction with strictly positive linearized pairings
for both active squared constraints yields a small feasible negative step by shrinking along that
direction until both quadratic corrections stay dominated. -/
private theorem existsSmallFeasibleNegativeStep_of_positivePairings_and_negativeQuadratic
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar w : StepVector n} {lambdaStar muStar : ℝ}
    (hDeltaNonneg : 0 ≤ Δ) (hXiNonneg : 0 ≤ ξ)
    (hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0)
    (hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0)
    (hTrustPairPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp w.ofLp 0)
    (hResidualPairPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp w.ofLp 1)
    (hNeg :
      inner ℝ w
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0) :
    ∃ v : StepVector n,
      dStar + v ∈ cdtFeasibleSet Δ ξ c A ∧
        inner ℝ v
          (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  -- Keep both active squared constraints nonnegative on a common short segment.
  rcases
      cdtSquaredConstraintZero_nonneg_on_small_segment_of_active_pairing_pos
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (x := dStar.ofLp) (d := w.ofLp) hTrustActiveSq hTrustPairPos with
    ⟨δ0, hδ0Pos, hδ0Prop⟩
  rcases
      cdtSquaredConstraintOne_nonneg_on_small_segment_of_active_pairing_pos
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (x := dStar.ofLp) (d := w.ofLp) hResidualActiveSq hResidualPairPos with
    ⟨δ1, hδ1Pos, hδ1Prop⟩
  let δ : ℝ := min δ0 δ1
  have hδPos : 0 < δ := by
    exact lt_min hδ0Pos hδ1Pos
  have hδMem0 : δ ∈ Set.Icc (0 : ℝ) δ0 := ⟨hδPos.le, min_le_left _ _⟩
  have hδMem1 : δ ∈ Set.Icc (0 : ℝ) δ1 := ⟨hδPos.le, min_le_right _ _⟩
  have hConstraint0Nonneg :
      0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • w).ofLp := by
    simpa [δ] using hδ0Prop δ hδMem0
  have hConstraint1Nonneg :
      0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp := by
    simpa [δ] using hδ1Prop δ hδMem1
  have hStepFeasible : dStar + δ • w ∈ cdtFeasibleSet Δ ξ c A := by
    -- Rewrite both squared constraints back to the original trust-region and residual bounds.
    rw [mem_cdtFeasibleSet_iff]
    constructor
    · have hConstraint0Nonneg' : 0 ≤ Δ ^ 2 - ‖dStar + δ • w‖ ^ 2 := by
        simpa [WithLp.toLp_ofLp 2] using hConstraint0Nonneg
      have hTrustSqLe : ‖dStar + δ • w‖ ^ 2 ≤ Δ ^ 2 := by
        linarith
      have hTrustLe : ‖dStar + δ • w‖ ≤ Δ := by
        nlinarith [sq_nonneg (‖dStar + δ • w‖), hDeltaNonneg, hTrustSqLe]
      exact hTrustLe
    · have hConstraint1Nonneg' :
          0 ≤ ξ ^ 2 - ‖cdtConstraintResidual c A (dStar + δ • w)‖ ^ 2 := by
        simpa [WithLp.toLp_ofLp 2] using hConstraint1Nonneg
      have hResidualSqLe :
          ‖cdtConstraintResidual c A (dStar + δ • w)‖ ^ 2 ≤ ξ ^ 2 := by
        linarith
      have hResidualLe : ‖cdtConstraintResidual c A (dStar + δ • w)‖ ≤ ξ := by
        nlinarith
          [sq_nonneg (‖cdtConstraintResidual c A (dStar + δ • w)‖), hXiNonneg, hResidualSqLe]
      exact hResidualLe
  have hδSqPos : 0 < δ ^ (2 : ℕ) := by
    positivity
  have hNegScaled :
      inner ℝ (δ • w)
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (δ • w)) < 0 := by
    -- The shifted quadratic scales by `δ²`, so the strict negativity survives the shrinking.
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    nlinarith [hNeg, hδSqPos]
  exact ⟨δ • w, hStepFeasible, hNegScaled⟩

/-- Helper for Chapter13 Theorem 13.5.1: if both multipliers vanish, any feasible step with
strictly negative shifted-Hessian quadratic value already contradicts the global optimality of
`dStar`, because the correction terms in the shifted-objective identity disappear. -/
private theorem false_of_zeroMultipliersFeasibleNegativeStep
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar v : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hLambdaZero : lambdaStar = 0)
    (hMuZero : muStar = 0)
    (hStepFeasible : dStar + v ∈ cdtFeasibleSet Δ ξ c A)
    (hNeg :
      inner ℝ v
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0) :
    False := by
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hObjectiveDiff :=
    shiftedObjectiveDifference_eq_constraintCorrections
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hB hOptimality v
  have hObjectiveLt :
      cdtObjective B g (dStar + v) < cdtObjective B g dStar := by
    have hNegB :
        inner ℝ v (Matrix.toEuclideanLin B v) < 0 := by
      simpa [hLambdaZero, hMuZero, cdtShiftedHessian] using hNeg
    have hObjectiveDiffZero :
        cdtObjective B g (dStar + v) - cdtObjective B g dStar =
          ((1 : ℝ) / 2) * inner ℝ v (Matrix.toEuclideanLin B v) := by
      rw [hLambdaZero, hMuZero] at hObjectiveDiff
      simpa [cdtShiftedHessian] using hObjectiveDiff
    have hHalfPos : 0 < (1 : ℝ) / 2 := by
      norm_num
    linarith
  have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + v) hStepFeasible
  exact (not_lt_of_ge hMin) hObjectiveLt

/-- Helper for Chapter13 Theorem 13.5.1: when both multipliers vanish, a common-tangent
negative direction can be perturbed slightly toward a strict interior direction so that both
squared constraints acquire positive first-order pairings, after which the existing small-step
feasibility lemma produces a feasible negative step. -/
private theorem existsSmallFeasibleNegativeStep_of_commonTangentNegativeDirection
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar w uInt : StepVector n} {lambdaStar muStar : ℝ}
    (hDeltaNonneg : 0 ≤ Δ) (hXiNonneg : 0 ≤ ξ)
    (hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0)
    (hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0)
    (hPair0Zero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp w.ofLp 0 = 0)
    (hPair1Zero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp w.ofLp 1 = 0)
    (hInteriorTrustPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp uInt.ofLp 0)
    (hInteriorResidualPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp uInt.ofLp 1)
    (hNeg :
      inner ℝ w
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0) :
    ∃ v : StepVector n,
      dStar + v ∈ cdtFeasibleSet Δ ξ c A ∧
        inner ℝ v
          (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  have hPairingAddSmul :
      ∀ (k : Fin 2) (u w' : Fin n → ℝ) (a : ℝ),
        problem.linearizedConstraintPairing dStar.ofLp (u + a • w') k =
          problem.linearizedConstraintPairing dStar.ofLp u k +
            a * problem.linearizedConstraintPairing dStar.ofLp w' k := by
    intro k u w' a
    -- The squared-owner linearized pairing is linear in the direction argument.
    rw [problem.linearizedConstraintPairing_eq]
    simp [mul_comm, mul_left_comm, mul_assoc]
  let quad : StepVector n → ℝ := fun z ↦
    inner ℝ z (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) z)
  have hQuadCont : Continuous fun t : ℝ ↦ quad (w + t • uInt) := by
    -- The shifted quadratic is continuous along the affine perturbation ray through `w`.
    have hRayCont : Continuous fun t : ℝ ↦ w + t • uInt :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hQuadCont' : Continuous quad := by
      exact
        continuous_id.inner
          ((LinearMap.toContinuousLinearMap
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar))).continuous)
    exact hQuadCont'.comp hRayCont
  have hNegEventually :
      ∀ᶠ t in nhds (0 : ℝ), quad (w + t • uInt) < 0 := by
    -- Negativity at `t = 0` persists for sufficiently small positive perturbations.
    have hNegAtZero : quad (w + (0 : ℝ) • uInt) < 0 := by
      simpa [quad] using hNeg
    exact (isOpen_lt hQuadCont continuous_const).mem_nhds hNegAtZero
  rcases Metric.mem_nhds_iff.mp hNegEventually with ⟨ε, hεPos, hεBall⟩
  let t : ℝ := ε / 2
  have htPos : 0 < t := by
    dsimp [t]
    positivity
  have htBall : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [t]
    have hHalfEps : ε / 2 < ε := by
      nlinarith
    have hHalfNonneg : 0 ≤ ε / 2 := by
      positivity
    rw [sub_zero, abs_of_nonneg hHalfNonneg]
    exact hHalfEps
  let z : StepVector n := w + t • uInt
  have hPairZTrust :
      0 < problem.linearizedConstraintPairing dStar.ofLp z.ofLp 0 := by
    -- The common-tangent zero pairing becomes strictly positive after adding the interior ray.
    rw [show z.ofLp = w.ofLp + t • uInt.ofLp by
      ext l
      simp [z]]
    rw [hPairingAddSmul 0 w.ofLp uInt.ofLp t, hPair0Zero]
    simpa [t, mul_comm] using mul_pos htPos hInteriorTrustPos
  have hPairZResidual :
      0 < problem.linearizedConstraintPairing dStar.ofLp z.ofLp 1 := by
    -- The same perturbation opens the residual boundary at first order as well.
    rw [show z.ofLp = w.ofLp + t • uInt.ofLp by
      ext l
      simp [z]]
    rw [hPairingAddSmul 1 w.ofLp uInt.ofLp t, hPair1Zero]
    simpa [t, mul_comm] using mul_pos htPos hInteriorResidualPos
  have hNegZ :
      inner ℝ z
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) z) < 0 := by
    -- Choose the perturbation size from the continuity neighborhood where negativity survives.
    exact hεBall htBall
  exact
    existsSmallFeasibleNegativeStep_of_positivePairings_and_negativeQuadratic
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (w := z) (lambdaStar := lambdaStar) (muStar := muStar)
      hDeltaNonneg hXiNonneg hTrustActiveSq hResidualActiveSq hPairZTrust hPairZResidual hNegZ

/-- Helper for Chapter13 Theorem 13.5.1: the scaled residual-image ray dominates half of the
baseline residual image norm after the positive-cross scaling choice. -/
private theorem transposeRayNormSq_lower_bound
    {A : JacobianMatrix n m} {uResidual uTrust : StepVector n} {S : ℝ}
    (hSPos : 0 < S)
    (hSgeAw :
      2 * ‖Matrix.toEuclideanLin A.transpose uTrust‖ /
          ‖Matrix.toEuclideanLin A.transpose uResidual‖ ≤ S)
    (hawResidualNormPos : 0 < ‖Matrix.toEuclideanLin A.transpose uResidual‖) :
    (S * ‖Matrix.toEuclideanLin A.transpose uResidual‖ / 2) ^ (2 : ℕ) ≤
      ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)‖ ^ (2 : ℕ) := by
  let awResidual : ConstraintVector m := Matrix.toEuclideanLin A.transpose uResidual
  let awTrust : ConstraintVector m := Matrix.toEuclideanLin A.transpose uTrust
  have hsub :=
    norm_sub_le (Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)) awTrust
  have hdiff :
      Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust) - awTrust = S • awResidual := by
    simp [awResidual, awTrust, sub_eq_add_neg, LinearMap.map_add]
  have hscaledNorm :
      ‖S • awResidual‖ ≤
        ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)‖ + ‖awTrust‖ := by
    calc
      ‖S • awResidual‖
          = ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust) - awTrust‖ := by
              rw [← hdiff]
      _ ≤ ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)‖ + ‖awTrust‖ := hsub
  have hScale :
      S * ‖awResidual‖ ≤
        ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)‖ + ‖awTrust‖ := by
    simpa [awResidual, norm_smul, Real.norm_of_nonneg hSPos.le] using hscaledNorm
  have hawTrustLe : ‖awTrust‖ ≤ S * ‖awResidual‖ / 2 := by
    have hmul :=
      mul_le_mul_of_nonneg_right hSgeAw (le_of_lt hawResidualNormPos)
    have hmul' :
        (2 * ‖Matrix.toEuclideanLin A.transpose uTrust‖ /
            ‖Matrix.toEuclideanLin A.transpose uResidual‖) *
          ‖Matrix.toEuclideanLin A.transpose uResidual‖ ≤
          S * ‖Matrix.toEuclideanLin A.transpose uResidual‖ := hmul
    have hraw : 2 * ‖awTrust‖ ≤ S * ‖awResidual‖ := by
      simpa [awResidual, awTrust, hawResidualNormPos.ne'] using hmul'
    have hmul'' : 2 * ‖awTrust‖ ≤ S * ‖awResidual‖ := hraw
    clear hmul hmul' hraw
    nlinarith
  have hHalf :
      S * ‖awResidual‖ / 2 ≤ ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)‖ := by
    nlinarith
  have hHalfNonneg : 0 ≤ S * ‖awResidual‖ / 2 := by positivity
  have hNormNonneg : 0 ≤ ‖Matrix.toEuclideanLin A.transpose (S • uResidual + uTrust)‖ := by
    exact norm_nonneg _
  nlinarith [hHalf, hHalfNonneg, hNormNonneg]

/-- Helper for Chapter13 Theorem 13.5.1: the positive-cross scale also keeps the Euclidean ray
norm under the doubled residual scale. -/
private theorem rayNormSq_upper_bound
    {uResidual uTrust : StepVector n} {S : ℝ}
    (hSPos : 0 < S)
    (hSgeU : ‖uTrust‖ / ‖uResidual‖ ≤ S)
    (huResidualNormPos : 0 < ‖uResidual‖) :
    ‖S • uResidual + uTrust‖ ^ (2 : ℕ) ≤ (2 * S * ‖uResidual‖) ^ (2 : ℕ) := by
  have hUpper :
      ‖S • uResidual + uTrust‖ ≤ S * ‖uResidual‖ + ‖uTrust‖ := by
    have h := norm_add_le (S • uResidual) uTrust
    simpa [norm_smul, Real.norm_of_nonneg hSPos.le] using h
  have huTrustLe : ‖uTrust‖ ≤ S * ‖uResidual‖ := by
    have hmul :=
      mul_le_mul_of_nonneg_right hSgeU (le_of_lt huResidualNormPos)
    calc
      ‖uTrust‖ = (‖uTrust‖ / ‖uResidual‖) * ‖uResidual‖ := by
        field_simp [huResidualNormPos.ne']
      _ ≤ S * ‖uResidual‖ := hmul
  have hUpper' : ‖S • uResidual + uTrust‖ ≤ 2 * S * ‖uResidual‖ := by
    nlinarith [hUpper, huTrustLe]
  have hUpperNonneg : 0 ≤ 2 * S * ‖uResidual‖ := by positivity
  have hNormNonneg : 0 ≤ ‖S • uResidual + uTrust‖ := norm_nonneg _
  nlinarith [hUpper', hUpperNonneg, hNormNonneg]

/-- Helper for Chapter13 Theorem 13.5.1: positive cross-pairings yield a positive scaling of the
residual-tangent direction where the trust and residual squared ray terms balance exactly. -/
private theorem existsPositiveCrossBalancingScale
    {A : JacobianMatrix n m} {uResidual uTrust : StepVector n} {pResidual pTrust : ℝ}
    (hpResidualPos : 0 < pResidual)
    (hpTrustPos : 0 < pTrust)
    (huTrustNonzero : uTrust ≠ 0)
    (hAuResidualNonzero : Matrix.toEuclideanLin A.transpose uResidual ≠ 0) :
    ∃ sStar : ℝ,
      0 < sStar ∧
        sStar * pResidual *
            ‖Matrix.toEuclideanLin A.transpose (sStar • uResidual + uTrust)‖ ^ (2 : ℕ) =
          pTrust * ‖sStar • uResidual + uTrust‖ ^ (2 : ℕ) := by
  let q0 : ℝ → ℝ := fun s ↦ ‖s • uResidual + uTrust‖ ^ (2 : ℕ)
  let q1 : ℝ → ℝ :=
    fun s ↦ ‖Matrix.toEuclideanLin A.transpose (s • uResidual + uTrust)‖ ^ (2 : ℕ)
  let G : ℝ → ℝ := fun s ↦ s * pResidual * q1 s - pTrust * q0 s
  have huResidualNonzero : uResidual ≠ 0 := by
    intro huResidualZero
    apply hAuResidualNonzero
    simp [huResidualZero]
  have hawResidualNormPos : 0 < ‖Matrix.toEuclideanLin A.transpose uResidual‖ := by
    exact norm_pos_iff.mpr hAuResidualNonzero
  have huResidualNormPos : 0 < ‖uResidual‖ := norm_pos_iff.mpr huResidualNonzero
  have hGCont : Continuous G := by
    have hq0Cont : Continuous q0 := by
      have hVecCont : Continuous fun s : ℝ ↦ s • uResidual + uTrust := by
        exact (continuous_id.smul continuous_const).add continuous_const
      exact hVecCont.norm.pow 2
    have hq1Cont : Continuous q1 := by
      have hVecCont :
          Continuous fun s : ℝ ↦ Matrix.toEuclideanLin A.transpose (s • uResidual + uTrust) := by
        exact
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)).continuous.comp
            ((continuous_id.smul continuous_const).add continuous_const)
      exact hVecCont.norm.pow 2
    have hLeft : Continuous fun s : ℝ ↦ s * pResidual * q1 s := by
      exact (continuous_id.mul continuous_const).mul hq1Cont
    have hRight : Continuous fun s : ℝ ↦ pTrust * q0 s := by
      exact continuous_const.mul hq0Cont
    exact hLeft.sub hRight
  have hG0Neg : G 0 < 0 := by
    have huTrustNormPos : 0 < ‖uTrust‖ ^ (2 : ℕ) := by
      exact sq_pos_of_pos (norm_pos_iff.mpr huTrustNonzero)
    have hG0 :
        G 0 = -(pTrust * ‖uTrust‖ ^ (2 : ℕ)) := by
      simp [G, q0, q1]
    rw [hG0]
    exact neg_neg_iff_pos.mpr (mul_pos hpTrustPos huTrustNormPos)
  let S₁ : ℝ := 2 * ‖Matrix.toEuclideanLin A.transpose uTrust‖ /
    ‖Matrix.toEuclideanLin A.transpose uResidual‖
  let S₂ : ℝ := ‖uTrust‖ / ‖uResidual‖
  let S₃ : ℝ := 16 * pTrust * ‖uResidual‖ ^ (2 : ℕ) /
    (pResidual * ‖Matrix.toEuclideanLin A.transpose uResidual‖ ^ (2 : ℕ))
  let S : ℝ := 1 + S₁ + S₂ + S₃
  have hSPos : 0 < S := by
    dsimp [S]
    positivity
  have hSgeAw :
      2 * ‖Matrix.toEuclideanLin A.transpose uTrust‖ /
          ‖Matrix.toEuclideanLin A.transpose uResidual‖ ≤ S := by
    have hRest : 0 ≤ 1 + S₂ + S₃ := by positivity
    dsimp [S, S₁]
    linarith
  have hSgeU : ‖uTrust‖ / ‖uResidual‖ ≤ S := by
    have hRest : 0 ≤ 1 + S₁ + S₃ := by positivity
    dsimp [S, S₂]
    linarith
  have hSgtDom :
      16 * pTrust * ‖uResidual‖ ^ (2 : ℕ) /
          (pResidual * ‖Matrix.toEuclideanLin A.transpose uResidual‖ ^ (2 : ℕ)) < S := by
    have hRest : 0 < 1 + S₁ + S₂ := by positivity
    dsimp [S, S₃]
    linarith
  have hq1Lower :
      (S * ‖Matrix.toEuclideanLin A.transpose uResidual‖ / 2) ^ (2 : ℕ) ≤ q1 S := by
    simpa [q1] using
      transposeRayNormSq_lower_bound
        (A := A) (uResidual := uResidual) (uTrust := uTrust) (S := S)
        hSPos hSgeAw hawResidualNormPos
  have hq0Upper :
      q0 S ≤ (2 * S * ‖uResidual‖) ^ (2 : ℕ) := by
    simpa [q0] using
      rayNormSq_upper_bound
        (uResidual := uResidual) (uTrust := uTrust) (S := S)
        hSPos hSgeU huResidualNormPos
  have hGPos : 0 < G S := by
    have hMain :
        4 * pTrust * ‖uResidual‖ ^ (2 : ℕ) <
          S * pResidual * ‖Matrix.toEuclideanLin A.transpose uResidual‖ ^ (2 : ℕ) / 4 := by
      have hDenPos :
          0 < pResidual * ‖Matrix.toEuclideanLin A.transpose uResidual‖ ^ (2 : ℕ) := by
        positivity
      have hMul :
          16 * pTrust * ‖uResidual‖ ^ (2 : ℕ) <
            S * (pResidual * ‖Matrix.toEuclideanLin A.transpose uResidual‖ ^ (2 : ℕ)) :=
        (div_lt_iff₀ hDenPos).mp hSgtDom
      nlinarith [hMul]
    have hSsqPos : 0 < S ^ (2 : ℕ) := sq_pos_of_pos hSPos
    have hScaleNonneg : 0 ≤ S * pResidual := by positivity
    have hLeftLower :
        S * pResidual * (S * ‖Matrix.toEuclideanLin A.transpose uResidual‖ / 2) ^ (2 : ℕ) ≤
          S * pResidual * q1 S := by
      exact mul_le_mul_of_nonneg_left hq1Lower hScaleNonneg
    have hRightUpper :
        pTrust * q0 S ≤ pTrust * (2 * S * ‖uResidual‖) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hq0Upper hpTrustPos.le
    have hCompare :
        pTrust * (2 * S * ‖uResidual‖) ^ (2 : ℕ) <
          S * pResidual * (S * ‖Matrix.toEuclideanLin A.transpose uResidual‖ / 2) ^ (2 : ℕ) := by
      have hLeftEq :
          pTrust * (2 * S * ‖uResidual‖) ^ (2 : ℕ) =
            S ^ (2 : ℕ) * (4 * pTrust * ‖uResidual‖ ^ (2 : ℕ)) := by
        ring
      have hRightEq :
          S * pResidual * (S * ‖Matrix.toEuclideanLin A.transpose uResidual‖ / 2) ^ (2 : ℕ) =
            S ^ (2 : ℕ) *
              (S * pResidual * ‖Matrix.toEuclideanLin A.transpose uResidual‖ ^ (2 : ℕ) / 4) := by
        ring
      rw [hLeftEq, hRightEq]
      exact mul_lt_mul_of_pos_left hMain hSsqPos
    have hMid :
        pTrust * (2 * S * ‖uResidual‖) ^ (2 : ℕ) < S * pResidual * q1 S :=
      lt_of_lt_of_le hCompare hLeftLower
    have hRightLtLeft : pTrust * q0 S < S * pResidual * q1 S :=
      lt_of_le_of_lt hRightUpper hMid
    have hGS : 0 < S * pResidual * q1 S - pTrust * q0 S := by
      exact sub_pos.mpr hRightLtLeft
    simpa [G] using hGS
  have hZeroBetween : (0 : ℝ) ∈ Set.Ioo (G 0) (G S) := by
    constructor
    · exact hG0Neg
    · exact hGPos
  obtain ⟨sStar, hsStar, hRoot⟩ :=
    intermediate_value_Ioo hSPos.le hGCont.continuousOn hZeroBetween
  refine ⟨sStar, hsStar.1, ?_⟩
  dsimp [G] at hRoot
  exact sub_eq_zero.mp hRoot

/-- Helper for Chapter13 Theorem 13.5.1: in the both-active branch with positive cross-pairings,
the negative eigenspace plane contains an exact boundary-return step whose shifted quadratic value
is strictly negative. -/
private theorem existsExactNegativeStep_of_bothActivePositiveCrossBranch
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar uTrust uResidual : StepVector n} {lambdaStar muStar : ℝ}
    (hH : (cdtShiftedHessian B A lambdaStar muStar).IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0)
    (hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0)
    (hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0)
    {aTrust bTrust aResidual bResidual : ℝ}
    (hTrustCoeffs :
      uTrust = aTrust • hH.eigenvectorBasis i + bTrust • hH.eigenvectorBasis j)
    (hResidualCoeffs :
      uResidual = aResidual • hH.eigenvectorBasis i + bResidual • hH.eigenvectorBasis j)
    (hTrustPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp uTrust.ofLp 0 = 0)
    (hResidualPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp uResidual.ofLp 1 = 0)
    (hResidualCrossPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp uResidual.ofLp 0)
    (hTrustCrossPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp uTrust.ofLp 1)
    (hAuResidualNonzero : Matrix.toEuclideanLin A.transpose uResidual ≠ 0) :
    ∃ v : StepVector n,
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + v).ofLp = 0 ∧
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + v).ofLp = 0 ∧
          inner ℝ v
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v) < 0 := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let pResidual : ℝ :=
    problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0
  let pTrust : ℝ :=
    problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1
  have huTrustNonzero : uTrust ≠ 0 := by
    intro huTrustZero
    have hPairZero :
        problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 = 0 := by
      simp [huTrustZero]
    exact hTrustCrossPos.ne' hPairZero
  have hpResidualPos : 0 < pResidual := hResidualCrossPos
  have hpTrustPos : 0 < pTrust := hTrustCrossPos
  obtain ⟨sStar, hsStar, hScaleEq⟩ :=
    existsPositiveCrossBalancingScale
      (A := A) (uResidual := uResidual) (uTrust := uTrust)
      (pResidual := pResidual) (pTrust := pTrust)
      hpResidualPos hpTrustPos huTrustNonzero hAuResidualNonzero
  let w : StepVector n := sStar • uResidual + uTrust
  have hWExpand :
      w =
        (sStar * aResidual + aTrust) • hH.eigenvectorBasis i +
          (sStar * bResidual + bTrust) • hH.eigenvectorBasis j := by
    ext l
    simp [w, hResidualCoeffs, hTrustCoeffs, PiLp.smul_apply, smul_eq_mul]
    ring
  have hPairW0 :
      problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 = sStar * pResidual := by
    rw [show w.ofLp = uTrust.ofLp + sStar • uResidual.ofLp by
      ext l
      simp [w, add_comm]]
    rw [linearizedConstraintPairing_add_smul
      problem dStar.ofLp uTrust.ofLp uResidual.ofLp 0 sStar, hTrustPairZero]
    ring
  have hPairW1 :
      problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 = pTrust := by
    rw [show w.ofLp = uTrust.ofLp + sStar • uResidual.ofLp by
      ext l
      simp [w, add_comm]]
    rw [linearizedConstraintPairing_add_smul
      problem dStar.ofLp uTrust.ofLp uResidual.ofLp 1 sStar, hResidualPairZero]
    ring
  have hWNonzero : w ≠ 0 := by
    intro hwZero
    have hPairZero :
        problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 = 0 := by
      simp [hwZero]
    have hPairPos : 0 < problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 := by
      rw [hPairW0]
      exact mul_pos hsStar hpResidualPos
    exact hPairPos.ne' hPairZero
  have hCoeffsNontrivial :
      ¬ (sStar * aResidual + aTrust = 0 ∧ sStar * bResidual + bTrust = 0) := by
    intro hZero
    have hwZero : w = 0 := by
      rw [hWExpand, hZero.1, hZero.2]
      simp
    exact hWNonzero hwZero
  have hNegW :
      inner ℝ w
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0 := by
    have hNegPlane :
        inner ℝ
            ((sStar * aResidual + aTrust) • hH.eigenvectorBasis i +
              (sStar * bResidual + bTrust) • hH.eigenvectorBasis j)
            (Matrix.toEuclideanLin
              (cdtShiftedHessian B A lambdaStar muStar)
              ((sStar * aResidual + aTrust) • hH.eigenvectorBasis i +
                (sStar * bResidual + bTrust) • hH.eigenvectorBasis j)) < 0 :=
      negativeQuadraticOnEigenvectorPairCombination
        (H := cdtShiftedHessian B A lambdaStar muStar) (hH := hH) hij
        (a := sStar * aResidual + aTrust) (b := sStar * bResidual + bTrust)
        hiNeg hjNeg hCoeffsNontrivial
    rw [hWExpand]
    simpa using hNegPlane
  have hAwWNonzero : Matrix.toEuclideanLin A.transpose w ≠ 0 := by
    intro hAwWZero
    have hPairZero :
        problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 = 0 := by
      rw [cdtSquaredConstraintOne_linearizedPairing]
      simp [w, hAwWZero]
    exact hpTrustPos.ne' (by rw [← hPairW1]; exact hPairZero)
  have hq1Pos : 0 < ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ) := by
    exact sq_pos_of_pos (norm_pos_iff.mpr hAwWNonzero)
  let δ : ℝ := pTrust / ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ)
  have hDeltaPair1 :
      δ * ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ) = pTrust := by
    dsimp [δ]
    field_simp [ne_of_gt hq1Pos]
  have hDeltaPair0 : δ * ‖w‖ ^ (2 : ℕ) = sStar * pResidual := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hq1Pos)]
    simpa [w, mul_comm, mul_left_comm, mul_assoc] using hScaleEq.symm
  have hStepOfLp : (dStar + δ • w).ofLp = dStar.ofLp + δ • w.ofLp := by
    ext l
    simp
  have hRay0' :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar.ofLp + δ • w.ofLp) =
        (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp +
          δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 -
            δ ^ (2 : ℕ) * ‖w‖ ^ (2 : ℕ) := by
    have hRay0 :=
      cdtSquaredConstraintZero_ray_eq
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp w.ofLp δ
    simpa using hRay0
  have hRay1' :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar.ofLp + δ • w.ofLp) =
        (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp +
          δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 -
            δ ^ (2 : ℕ) * ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ) := by
    have hRay1 :=
      cdtSquaredConstraintOne_ray_eq
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp w.ofLp δ
    simpa using hRay1
  have hConstraint0 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • w).ofLp = 0 := by
    calc
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • w).ofLp
          = (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar.ofLp + δ • w.ofLp) := by
              rw [hStepOfLp]
      _ =
            (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp +
              δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 -
                δ ^ (2 : ℕ) * ‖w‖ ^ (2 : ℕ) := hRay0'
      _ = 0 := by
            rw [hTrustActiveSq, hPairW0]
            have hDeltaPair0' : sStar * pResidual = δ * ‖w‖ ^ (2 : ℕ) := by
              simpa using hDeltaPair0.symm
            rw [hDeltaPair0']
            ring
  have hConstraint1 :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp = 0 := by
    calc
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • w).ofLp
          = (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar.ofLp + δ • w.ofLp) := by
              rw [hStepOfLp]
      _ =
            (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp +
              δ * problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 -
                δ ^ (2 : ℕ) * ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ) := hRay1'
      _ = 0 := by
            rw [hResidualActiveSq, hPairW1]
            have hDeltaPair1' :
                pTrust = δ * ‖Matrix.toEuclideanLin A.transpose w‖ ^ (2 : ℕ) := by
              simpa using hDeltaPair1.symm
            rw [hDeltaPair1']
            ring
  have hδSqPos : 0 < δ ^ (2 : ℕ) := by
    have hδPos : 0 < δ := by
      dsimp [δ]
      exact div_pos hpTrustPos hq1Pos
    positivity
  have hNegScaled :
      inner ℝ (δ • w)
        (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (δ • w)) < 0 := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    have hScaledEq :
        δ * (δ * inner ℝ w (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w)) =
          δ ^ (2 : ℕ) *
            inner ℝ w (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) := by
      ring
    rw [hScaledEq]
    exact mul_neg_of_pos_of_neg hδSqPos hNegW
  exact ⟨δ • w, hConstraint0, hConstraint1, hNegScaled⟩

/-- Helper for Chapter13 Theorem 13.5.1: the positive-cross both-active branch contradicts CDT
global optimality by producing an exact boundary-return step with negative shifted quadratic
value. -/
private theorem false_of_bothActivePositiveCrossBranch
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar uTrust uResidual : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm) (hDeltaPos : 0 < Δ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hH : (cdtShiftedHessian B A lambdaStar muStar).IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0)
    (hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0)
    (hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0)
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    {aTrust bTrust aResidual bResidual : ℝ}
    (hTrustCoeffs :
      uTrust = aTrust • hH.eigenvectorBasis i + bTrust • hH.eigenvectorBasis j)
    (hResidualCoeffs :
      uResidual = aResidual • hH.eigenvectorBasis i + bResidual • hH.eigenvectorBasis j)
    (hTrustPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp uTrust.ofLp 0 = 0)
    (hResidualPairZero :
      (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
        dStar.ofLp uResidual.ofLp 1 = 0)
    (hResidualCrossPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp uResidual.ofLp 0)
    (hTrustCrossPos :
      0 <
        (cdtSquaredConstrainedProblem B g A c Δ ξ).linearizedConstraintPairing
          dStar.ofLp uTrust.ofLp 1)
    (hAuResidualNonzero : Matrix.toEuclideanLin A.transpose uResidual ≠ 0) :
    False := by
  obtain ⟨v, hConstraint0, hConstraint1, hNegV⟩ :=
    existsExactNegativeStep_of_bothActivePositiveCrossBranch
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (uTrust := uTrust) (uResidual := uResidual)
      (lambdaStar := lambdaStar) (muStar := muStar)
      hH hij hiNeg hjNeg hTrustActiveSq hResidualActiveSq
      (aTrust := aTrust) (bTrust := bTrust)
      (aResidual := aResidual) (bResidual := bResidual)
      hTrustCoeffs hResidualCoeffs hTrustPairZero hResidualPairZero
      hResidualCrossPos hTrustCrossPos hAuResidualNonzero
  exact
    false_of_bothActiveExactNegativeStep
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (v := v) (lambdaStar := lambdaStar) (muStar := muStar)
      hB hDeltaPos hSolution hOptimality hTrustActive hResidualActive
      hConstraint0 hConstraint1 hNegV

/-- Helper for Chapter13 Theorem 13.5.1: in the both-active noncollinear branch, two negative
eigenvalues would have to produce an exact boundary-preserving negative step. This theorem
isolates that remaining source-faithful geometry from the final dispatcher of the main theorem. -/
private theorem bothActiveNoncollinear_noTwoNegativeEigenvalues
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ}
    (hB : B.IsSymm) (hDeltaPos : 0 < Δ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hH : (cdtShiftedHessian B A lambdaStar muStar).IsHermitian)
    {i j : Fin n} (hij : i ≠ j)
    (hiNeg : hH.eigenvalues i < 0)
    (hjNeg : hH.eigenvalues j < 0)
    (xInt : Fin n → ℝ)
    (hStrict0 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 xInt)
    (hStrict1 : 0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 xInt)
    (hTrustActive : ‖dStar‖ = Δ)
    (hResidualActive : ‖cdtConstraintResidual c A dStar‖ = ξ)
    (hNoncollinear :
      ¬ ∃ eta : ℝ,
        Matrix.toEuclideanLin A (cdtConstraintResidual c A dStar) = eta • dStar) :
    False := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  let yStar : StepVector n := Matrix.toEuclideanLin A rStar
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hξ : 0 ≤ ξ := by
    rw [← hResidualActive]
    exact norm_nonneg rStar
  have hTrustActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 := by
    -- Rewrite the active trust-region boundary in the squared owner.
    rw [cdtSquaredProblem_constraint_zero]
    nlinarith [hTrustActive]
  have hResidualActiveSq :
      (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp = 0 := by
    -- Rewrite the active residual boundary in the squared owner.
    rw [cdtSquaredProblem_constraint_one]
    nlinarith [hResidualActive]
  -- Route correction: the theorem body no longer carries the two-active geometry inline. The
  -- remaining blocker is exactly the source-style construction of a negative-plane perturbation
  -- that returns simultaneously to both active boundaries.
  have hxStar : dStar.ofLp ∈ problem := by
    -- The squared owner sees the same feasible base point.
    change dStar.ofLp ∈ (cdtSquaredProblem B g A c Δ ξ).feasibleSet
    exact
      (mem_cdtSquaredProblem_iff (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp).2 <|
        (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          hDeltaPos.le hξ dStar.ofLp).2
          hSolutionData.1
  have hConstraintGradients :
      problem.HasConstraintGradientsAt dStar.ofLp :=
    cdtSquaredConstrainedProblem_hasConstraintGradientsAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp
  have hLocalMin :
      IsLocalMinOn problem.objective problem.feasibleSet dStar.ofLp :=
    cdtSquaredIsLocalMinOn_of_isCdtSolution
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      hDeltaPos.le hξ hSolution
  have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective dStar.ofLp :=
    cdtSquaredConstrainedProblem_objectiveContDiffAt
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp
  have hConstraintC2 :
      ∀ i : Fin 2, ContDiffAt ℝ 2 (problem.constraint i) dStar.ofLp := by
    intro i
    exact
      cdtSquaredConstrainedProblem_constraintContDiffAt
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) i dStar.ofLp
  have hSetup : problem.ConstraintQualificationSetupAt dStar.ofLp := by
    refine problem.constraintQualificationSetupAt_of_hasConstraintContDiffAt dStar.ofLp ?_
    intro k
    exact (hConstraintC2 k).of_le (by norm_num)
  have hStrictInteriorDirectionTrust :
      0 <
        problem.linearizedConstraintPairing dStar.ofLp
          (WithLp.toLp 2 xInt - dStar).ofLp 0 :=
    cdtSquaredConstraintZero_pairing_pos_of_active_displacement
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (xInt := xInt) hTrustActiveSq hStrict0
  have hStrictInteriorDirectionResidual :
      0 <
        problem.linearizedConstraintPairing dStar.ofLp
          (WithLp.toLp 2 xInt - dStar).ofLp 1 :=
    cdtSquaredConstraintOne_pairing_pos_of_active_displacement
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (xInt := xInt) hResidualActiveSq hStrict1
  have hCommonTangentLinearizedNull :
      ∀ {w : StepVector n},
        w ≠ 0 →
          problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 = 0 →
            problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 = 0 →
              w.ofLp ∈
                problem.linearizedNullConstraintDirections dStar.ofLp
                  ![lambdaStar / 2, muStar / 2] := by
    intro w hwNonzero hPair0 hPair1
    -- Freeze the easy linearized-null packaging so the final branch only asks for the genuinely
    -- missing sequential-null or exact-return bridge.
    exact
      commonTangentLinearizedNull
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (w := w) (lambdaStar := lambdaStar) (muStar := muStar)
        hxStar hConstraintGradients hwNonzero hPair0 hPair1
  have hKKTsq : problem.IsKKTPoint dStar.ofLp ![lambdaStar / 2, muStar / 2] :=
    cdtSquaredKKTPoint_of_cdtOptimalityPair
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hB hSolution hOptimality
  have hCQsq : problem.ConstraintQualificationAt dStar.ofLp :=
    cdtSquaredConstraintQualificationAt_of_strictFeasible
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (xStar := dStar.ofLp) (xInt := xInt) hxStar hConstraintGradients hStrict0 hStrict1
  have hLicq :
      problem.LicqAt dStar.ofLp :=
    cdtSquaredLicqAt_of_activeNoncollinear
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar)
      hConstraintGradients
      (by
        intro hdStarZero
        have hDeltaZero : Δ = 0 := by
          simpa [hdStarZero] using hTrustActive.symm
        exact (ne_of_gt hDeltaPos) hDeltaZero)
      hTrustActiveSq hResidualActiveSq hNoncollinear
  obtain ⟨aTrust, bTrust, aResidual, bResidual, uTrust, uResidual, hTrustCoeffs,
      hResidualCoeffs, hTrustPairZero, hResidualPairZero, hResidualOnTrustNonneg,
      hTrustOnResidualNonneg, hNegTrust, hNegResidual⟩ :=
    signNormalizedTangentialDirections_eq_eigenplaneCombinations
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
      hH hij hiNeg hjNeg
  by_cases hResidualEndpoint :
      0 < problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 ∧
        Matrix.toEuclideanLin A.transpose uResidual = 0
  · rcases hResidualEndpoint with
      ⟨hTrustPairPos, hAwZero⟩
    obtain ⟨v, hConstraint0, hConstraint1, hNegV⟩ :=
      exactNegativeStep_of_residualTangentEndpoint
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (w := uResidual) (lambdaStar := lambdaStar) (muStar := muStar)
        hTrustActive hResidualActive hTrustPairPos hResidualPairZero hAwZero hNegResidual
    -- The normalized residual endpoint already gives the exact both-boundary contradiction.
    exact
      false_of_bothActiveExactNegativeStep
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (v := v) (lambdaStar := lambdaStar) (muStar := muStar)
        hB hDeltaPos hSolution hOptimality hTrustActive hResidualActive
        hConstraint0 hConstraint1 hNegV
  · -- TODO: the remaining blocker is now minimal. Either one endpoint is genuinely
    -- common-tangent and needs the Chapter 8 second-order exclusion, or the normalized off-
    -- diagonal pairings are both strictly positive and the exact common-return-time argument must
    -- be finished on the explicit eigenplane pair `(uTrust, uResidual)`. The normalized
    -- residual-endpoint kernel case has already been ruled out above.
    -- The final contradiction is still isolated in `false_of_bothActiveExactNegativeStep`.
    have hNormalizedDegenerate :
        problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 = 0 ∨
          problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 = 0 ∨
            (0 <
                problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 ∧
              0 <
                problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 ∧
              Matrix.toEuclideanLin A.transpose uResidual ≠ 0) := by
      by_cases hResidualCrossZero :
          problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 = 0
      · exact Or.inl hResidualCrossZero
      · by_cases hTrustCrossZero :
            problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 = 0
        · exact Or.inr (Or.inl hTrustCrossZero)
        · have hResidualCrossPos :
              0 < problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 := by
            have hResidualCrossNe :
                0 ≠ problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 := by
              simpa [eq_comm] using hResidualCrossZero
            exact lt_of_le_of_ne hTrustOnResidualNonneg hResidualCrossNe
          have hTrustCrossPos :
              0 < problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 := by
            have hTrustCrossNe :
                0 ≠ problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 := by
              simpa [eq_comm] using hTrustCrossZero
            exact lt_of_le_of_ne hResidualOnTrustNonneg hTrustCrossNe
          have hAuResidualNonzero :
              Matrix.toEuclideanLin A.transpose uResidual ≠ 0 := by
            intro hAuResidualZero
            exact hResidualEndpoint ⟨hResidualCrossPos, hAuResidualZero⟩
          exact Or.inr (Or.inr ⟨hResidualCrossPos, hTrustCrossPos, hAuResidualNonzero⟩)
    have hPlaneData :
        uTrust = aTrust • hH.eigenvectorBasis i + bTrust • hH.eigenvectorBasis j ∧
          uResidual =
            aResidual • hH.eigenvectorBasis i + bResidual • hH.eigenvectorBasis j := by
      exact ⟨hTrustCoeffs, hResidualCoeffs⟩
    by_cases hZeroMultipliers : lambdaStar = 0 ∧ muStar = 0
    · rcases hZeroMultipliers with ⟨hLambdaZero, hMuZero⟩
      have hInteriorDirection :
          0 <
              problem.linearizedConstraintPairing dStar.ofLp
                (WithLp.toLp 2 xInt - dStar).ofLp 0 ∧
            0 <
              problem.linearizedConstraintPairing dStar.ofLp
                (WithLp.toLp 2 xInt - dStar).ofLp 1 := by
        exact ⟨hStrictInteriorDirectionTrust, hStrictInteriorDirectionResidual⟩
      rcases hNormalizedDegenerate with hResidualCrossZero | hTrustDegenerate
      · obtain ⟨v, hStepFeasible, hNegV⟩ :=
          existsSmallFeasibleNegativeStep_of_commonTangentNegativeDirection
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (dStar := dStar) (w := uResidual) (uInt := (WithLp.toLp 2 xInt - dStar))
            (lambdaStar := lambdaStar) (muStar := muStar)
            hDeltaPos.le hξ hTrustActiveSq hResidualActiveSq
            hResidualCrossZero hResidualPairZero
            hInteriorDirection.1 hInteriorDirection.2 hNegResidual
        -- Zero multipliers reduce the contradiction to a feasible negative step.
        exact
          false_of_zeroMultipliersFeasibleNegativeStep
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (dStar := dStar) (v := v) (lambdaStar := lambdaStar) (muStar := muStar)
            hB hSolution hOptimality hLambdaZero hMuZero hStepFeasible hNegV
      · rcases hTrustDegenerate with hTrustCrossZero | hPositiveCross
        · obtain ⟨v, hStepFeasible, hNegV⟩ :=
            existsSmallFeasibleNegativeStep_of_commonTangentNegativeDirection
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (dStar := dStar) (w := uTrust) (uInt := (WithLp.toLp 2 xInt - dStar))
              (lambdaStar := lambdaStar) (muStar := muStar)
              hDeltaPos.le hξ hTrustActiveSq hResidualActiveSq
              hTrustPairZero hTrustCrossZero
              hInteriorDirection.1 hInteriorDirection.2 hNegTrust
          -- The trust-tangent common-tangent branch closes by the same zero-multiplier argument.
          exact
            false_of_zeroMultipliersFeasibleNegativeStep
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (dStar := dStar) (v := v) (lambdaStar := lambdaStar) (muStar := muStar)
              hB hSolution hOptimality hLambdaZero hMuZero hStepFeasible hNegV
        · rcases hPositiveCross with ⟨hResidualCrossPos, hTrustCrossPos, _⟩
          let w : StepVector n := uResidual + uTrust
          have hPairWTrust :
              0 < problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 := by
            -- The mixed plane direction inherits the positive trust pairing from `uResidual`.
            rw [show w.ofLp = uResidual.ofLp + (1 : ℝ) • uTrust.ofLp by
              ext l
              simp [w]]
            rw [linearizedConstraintPairing_add_smul
              problem dStar.ofLp uResidual.ofLp uTrust.ofLp 0 1, hTrustPairZero]
            simpa using hResidualCrossPos
          have hPairWResidual :
              0 < problem.linearizedConstraintPairing dStar.ofLp w.ofLp 1 := by
            -- The same mixed direction inherits the positive residual pairing from `uTrust`.
            rw [show w.ofLp = uResidual.ofLp + (1 : ℝ) • uTrust.ofLp by
              ext l
              simp [w]]
            rw [linearizedConstraintPairing_add_smul
              problem dStar.ofLp uResidual.ofLp uTrust.ofLp 1 1, hResidualPairZero]
            simpa using hTrustCrossPos
          have hCoeffsNontrivial :
              ¬ (aResidual + aTrust = 0 ∧ bResidual + bTrust = 0) := by
            intro hZero
            have hwZero : w = 0 := by
              dsimp [w]
              rw [hResidualCoeffs, hTrustCoeffs]
              have ha : aTrust = -aResidual := by linarith [hZero.1]
              have hb : bTrust = -bResidual := by linarith [hZero.2]
              simp [ha, hb, add_assoc, add_left_comm, add_comm]
            have hPairZero :
                problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 = 0 := by
              simpa [hwZero] using
                (show problem.linearizedConstraintPairing dStar.ofLp (0 : StepVector n).ofLp 0 = 0 by
                  simp)
            exact hPairWTrust.ne' hPairZero
          have hNegW :
              inner ℝ w
                (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0 := by
            -- The plane spanned by the two negative eigenvectors stays strictly negative on every
            -- nontrivial linear combination.
            have hNegPlane :
                inner ℝ
                    ((aResidual + aTrust) • hH.eigenvectorBasis i +
                      (bResidual + bTrust) • hH.eigenvectorBasis j)
                    (Matrix.toEuclideanLin
                      (cdtShiftedHessian B A lambdaStar muStar)
                      ((aResidual + aTrust) • hH.eigenvectorBasis i +
                        (bResidual + bTrust) • hH.eigenvectorBasis j)) < 0 :=
              negativeQuadraticOnEigenvectorPairCombination
                (H := cdtShiftedHessian B A lambdaStar muStar) (hH := hH) hij
                (a := aResidual + aTrust) (b := bResidual + bTrust)
                hiNeg hjNeg hCoeffsNontrivial
            simpa [hResidualCoeffs, hTrustCoeffs, w, smul_add, add_smul, add_assoc,
              add_left_comm, add_comm] using hNegPlane
          obtain ⟨v, hStepFeasible, hNegV⟩ :=
            existsSmallFeasibleNegativeStep_of_positivePairings_and_negativeQuadratic
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (dStar := dStar) (w := w) (lambdaStar := lambdaStar) (muStar := muStar)
              hDeltaPos.le hξ hTrustActiveSq hResidualActiveSq hPairWTrust hPairWResidual hNegW
          exact
            false_of_zeroMultipliersFeasibleNegativeStep
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (dStar := dStar) (v := v) (lambdaStar := lambdaStar) (muStar := muStar)
              hB hSolution hOptimality hLambdaZero hMuZero hStepFeasible hNegV
    -- TODO: the remaining blocker is now fully localized to the genuinely nonzero-multiplier
    -- geometry. The zero-multiplier branch is closed above, including the common-tangent cases.
    -- What remains is:
    -- 1. common-tangent contradiction for `uResidual` or `uTrust` when at least one multiplier is
    --    positive, using the Chapter 8 sequential-null bridge rather than the zero-multiplier
    --    feasible-step perturbation;
    -- 2. exact one-positive/both-positive boundary-return constructions in the strict
    --    positive-cross branch.
    have hResidualLinearizedNull_of_zero :
        problem.linearizedConstraintPairing dStar.ofLp uResidual.ofLp 0 = 0 →
          uResidual.ofLp ∈
            problem.linearizedNullConstraintDirections dStar.ofLp
              ![lambdaStar / 2, muStar / 2] := by
      intro hResidualCrossZero
      have hResidualNonzero : uResidual ≠ 0 := by
        intro huResidualZero
        simpa [huResidualZero] using hNegResidual
      exact hCommonTangentLinearizedNull hResidualNonzero hResidualCrossZero hResidualPairZero
    have hTrustLinearizedNull_of_zero :
        problem.linearizedConstraintPairing dStar.ofLp uTrust.ofLp 1 = 0 →
          uTrust.ofLp ∈
            problem.linearizedNullConstraintDirections dStar.ofLp
              ![lambdaStar / 2, muStar / 2] := by
      intro hTrustCrossZero
      have hTrustNonzero : uTrust ≠ 0 := by
        intro huTrustZero
        simpa [huTrustZero] using hNegTrust
      exact hCommonTangentLinearizedNull hTrustNonzero hTrustPairZero hTrustCrossZero
    rcases hNormalizedDegenerate with hResidualCrossZero | hTrustDegenerate
    · have hSeq :
          uResidual.ofLp ∈
            problem.sequentialNullConstraintDirections dStar.ofLp
              ![lambdaStar / 2, muStar / 2] :=
        mem_sequentialNullConstraintDirections_of_mem_linearizedNull_of_licq
          problem dStar.ofLp uResidual.ofLp ![lambdaStar / 2, muStar / 2]
          hxStar hSetup
          hLicq hKKTsq
          (hResidualLinearizedNull_of_zero hResidualCrossZero)
      have hNonneg :
          0 ≤
            inner ℝ uResidual
              (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) uResidual) :=
        shiftedQuadraticNonneg_of_memSequentialNull
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (dStar := dStar) (v := uResidual) (lambdaStar := lambdaStar) (muStar := muStar)
          hB hLocalMin hObjectiveC2 hConstraintC2 hCQsq hKKTsq hSeq
      exact (not_lt_of_ge hNonneg) hNegResidual
    · rcases hTrustDegenerate with hTrustCrossZero | hPositiveCross
      · have hSeq :
            uTrust.ofLp ∈
              problem.sequentialNullConstraintDirections dStar.ofLp
                ![lambdaStar / 2, muStar / 2] :=
          mem_sequentialNullConstraintDirections_of_mem_linearizedNull_of_licq
            problem dStar.ofLp uTrust.ofLp ![lambdaStar / 2, muStar / 2]
            hxStar hSetup
            hLicq hKKTsq
            (hTrustLinearizedNull_of_zero hTrustCrossZero)
        have hNonneg :
            0 ≤
              inner ℝ uTrust
                (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) uTrust) :=
          shiftedQuadraticNonneg_of_memSequentialNull
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (dStar := dStar) (v := uTrust) (lambdaStar := lambdaStar) (muStar := muStar)
            hB hLocalMin hObjectiveC2 hConstraintC2 hCQsq hKKTsq hSeq
        exact (not_lt_of_ge hNonneg) hNegTrust
      · rcases hPositiveCross with ⟨hResidualCrossPos, hTrustCrossPos, hAuResidualNonzero⟩
        exact
          false_of_bothActivePositiveCrossBranch
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (dStar := dStar) (uTrust := uTrust) (uResidual := uResidual)
            (lambdaStar := lambdaStar) (muStar := muStar)
            hB hDeltaPos hSolution hOptimality hH hij hiNeg hjNeg
            hTrustActiveSq hResidualActiveSq hTrustActive hResidualActive
            (aTrust := aTrust) (bTrust := bTrust)
            (aResidual := aResidual) (bResidual := bResidual)
            hTrustCoeffs hResidualCoeffs hTrustPairZero hResidualPairZero
            hResidualCrossPos hTrustCrossPos hAuResidualNonzero

/-- Chapter13 Theorem 13.5.1 (2): under the same CDT subproblem hypotheses as in `(1)`, if the
optimality multipliers `lambdaStar` and `muStar` are unique, then the shifted matrix
`H(lambdaStar, muStar) = B + lambdaStar I + muStar A Aᵀ` has at most one negative eigenvalue. -/
theorem cdtShiftedHessianHasAtMostOneNegativeEigenvalue_of_uniqueMultipliers
    {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ} (hB : B.IsSymm)
    (hConstraintQualification : 0 < Δ ∧ cdtXiMin Δ c A < ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hUnique :
      ∀ {lambda mu},
        IsCdtOptimalityPair B g A c Δ ξ dStar lambda mu →
          lambda = lambdaStar ∧ mu = muStar) :
    (cdtShiftedHessian B A lambdaStar muStar).HasAtMostOneNegativeEigenvalue := by
  let problem := cdtSquaredConstrainedProblem B g A c Δ ξ
  let rStar : ConstraintVector m := cdtConstraintResidual c A dStar
  let yStar : StepVector n := Matrix.toEuclideanLin A rStar
  have hH :
      (cdtShiftedHessian B A lambdaStar muStar).IsHermitian :=
    cdtShiftedHessian_isHermitian hB A lambdaStar muStar
  have hSolutionData :
      dStar ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) dStar :=
    (isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn B g A c Δ ξ dStar).1 hSolution
  have hξ : 0 ≤ ξ := by
    have hResidualLe :
        ‖cdtConstraintResidual c A dStar‖ ≤ ξ :=
      (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1 |>.2
    nlinarith [norm_nonneg (cdtConstraintResidual c A dStar), hResidualLe]
  have hxStar : dStar.ofLp ∈ problem := by
    -- The squared owner sees exactly the same feasible base point after the `ℓ₂` transport.
    change dStar.ofLp ∈ (cdtSquaredProblem B g A c Δ ξ).feasibleSet
    exact
      (mem_cdtSquaredProblem_iff (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        dStar.ofLp).2 <|
      (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          hConstraintQualification.1.le
          hξ dStar.ofLp).2
          hSolutionData.1
  obtain ⟨xInt, hStrict0, hStrict1⟩ :=
    existsStrictlyFeasibleCdtSquaredPoint
      (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
      hConstraintQualification.1 hConstraintQualification.2
  have hCollinearBranch :
      ∀ {eta : ℝ}, ‖dStar‖ = Δ → ‖rStar‖ = ξ → yStar = eta • dStar →
        (cdtShiftedHessian B A lambdaStar muStar).HasAtMostOneNegativeEigenvalue := by
    intro eta hTrustActive hResidualActive hCollinear
    -- The collinear both-active branch is now closed as a standalone helper, so the remaining
    -- theorem-body work only needs the one-active and independent both-active geometries.
    simpa [rStar, yStar] using
      collinearResidualImage_hasAtMostOneNegativeEigenvalue
        (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
        (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar) (eta := eta)
        hB hConstraintQualification.1 hSolution hOptimality hUnique
        hTrustActive hResidualActive hCollinear
  rw [Matrix.hasAtMostOneNegativeEigenvalue_iff hH]
  intro i j hij
  rintro ⟨hiNeg, hjNeg⟩
  have hRemainingGeometry :
      ((‖dStar‖ = Δ ∧ ‖rStar‖ = ξ ∧ ¬ ∃ eta : ℝ, yStar = eta • dStar) ∨
        (¬ (‖dStar‖ = Δ ∧ ‖rStar‖ = ξ) ∧ (‖dStar‖ = Δ ∨ ‖rStar‖ = ξ))) →
        False := by
    -- Route correction: only the branch geometry remains here. All analytic contradictions are
    -- already packaged in the dedicated one-active and both-active helper theorems.
    intro hBranch
    by_cases hTrustOnly : ‖dStar‖ = Δ ∧ ¬ ‖rStar‖ = ξ
    · rcases hTrustOnly with ⟨hTrustActive, hResidualNe⟩
      have hResidualLe : ‖rStar‖ ≤ ξ :=
        (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1 |>.2
      have hResidualLt : ‖rStar‖ < ξ := lt_of_le_of_ne hResidualLe hResidualNe
      have hMuZero : muStar = 0 := by
        nlinarith [hOptimality.residualComplementarity, hResidualLt]
      have hTrustActiveSq :
          (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp = 0 := by
        rw [cdtSquaredProblem_constraint_zero]
        nlinarith [hTrustActive]
      have hResidualSqPos :
          0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp := by
        rw [cdtSquaredProblem_constraint_one]
        nlinarith [norm_nonneg rStar, hResidualLt]
      obtain ⟨a, b, hab, hOrth, hNeg⟩ :=
        existsNegativeEigenplaneCombination_orthogonalTo hH hij dStar hiNeg hjNeg
      let w : StepVector n := a • hH.eigenvectorBasis i + b • hH.eigenvectorBasis j
      have hNegW :
          inner ℝ w
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) w) < 0 := by
        simpa [w] using hNeg
      have hWNonzero : w ≠ 0 := by
        intro hw
        simpa [hw] using hNegW
      let u : StepVector n := WithLp.toLp 2 xInt - dStar
      have hPairWZero :
          problem.linearizedConstraintPairing dStar.ofLp w.ofLp 0 = 0 := by
        rw [cdtSquaredConstraintZero_linearizedPairing]
        simpa [w, WithLp.toLp_ofLp 2 dStar, WithLp.toLp_ofLp 2 w, hOrth]
      have hPairUPos :
          0 < problem.linearizedConstraintPairing dStar.ofLp u.ofLp 0 := by
        simpa [u, WithLp.toLp_ofLp 2 dStar] using
          cdtSquaredConstraintZero_pairing_pos_of_active_of_strictFeasible
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (xStar := dStar.ofLp) (xInt := xInt) hTrustActiveSq hStrict0
      let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      let dSeq : ℕ → StepVector n := fun k ↦ w + ε k • u
      have hDSeqTendsto : Filter.Tendsto dSeq Filter.atTop (nhds w) := by
        have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hSmul :
            Filter.Tendsto (fun k ↦ ε k • u) Filter.atTop (nhds ((0 : ℝ) • u)) := by
          exact hEps.smul tendsto_const_nhds
        simpa [dSeq, zero_smul] using (tendsto_const_nhds.add hSmul)
      have hPairSeq :
          ∀ k,
            problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 =
              ε k * problem.linearizedConstraintPairing dStar.ofLp u.ofLp 0 := by
        intro k
        rw [show (dSeq k).ofLp = w.ofLp + ε k • u.ofLp by simp [dSeq]]
        rw [linearizedConstraintPairing_add_smul
          problem dStar.ofLp w.ofLp u.ofLp 0 (ε k), hPairWZero]
        ring
      have hPairSeqPos :
          ∀ k, 0 < problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 := by
        intro k
        rw [hPairSeq]
        have hEpsPos : 0 < ε k := by positivity
        exact mul_pos hEpsPos hPairUPos
      let delta : ℕ → ℝ := fun k ↦
        problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 / ‖dSeq k‖ ^ (2 : ℕ)
      have hDSeqNonzero : ∀ k, dSeq k ≠ 0 := by
        intro k hk
        have hPairZero :
            problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 = 0 := by
          simp [dSeq, hk]
        exact (hPairSeqPos k).ne' hPairZero
      have hDeltaPos : ∀ k, 0 < delta k := by
        intro k
        dsimp [delta]
        have hDenomPos : 0 < ‖dSeq k‖ ^ (2 : ℕ) := by
          have hNormPos : 0 < ‖dSeq k‖ := norm_pos_iff.mpr (hDSeqNonzero k)
          positivity
        exact div_pos (hPairSeqPos k) hDenomPos
      have hNumTendsto :
          Filter.Tendsto
            (fun k ↦ problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0)
            Filter.atTop
            (nhds 0) := by
        have hEps : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hMul :
            Filter.Tendsto
              (fun k ↦ ε k * problem.linearizedConstraintPairing dStar.ofLp u.ofLp 0)
              Filter.atTop
              (nhds (0 * problem.linearizedConstraintPairing dStar.ofLp u.ofLp 0)) := by
          exact hEps.mul tendsto_const_nhds
        have hEqFun :
            (fun k ↦ problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0) =
              fun k ↦ ε k * problem.linearizedConstraintPairing dStar.ofLp u.ofLp 0 := by
          funext k
          exact hPairSeq k
        rw [hEqFun]
        simpa using hMul
      have hDenomTendsto :
          Filter.Tendsto (fun k ↦ ‖dSeq k‖ ^ (2 : ℕ)) Filter.atTop (nhds (‖w‖ ^ (2 : ℕ))) := by
        have hCont : Continuous fun z : StepVector n ↦ ‖z‖ ^ (2 : ℕ) :=
          continuous_norm.pow 2
        change Filter.Tendsto ((fun z : StepVector n ↦ ‖z‖ ^ (2 : ℕ)) ∘ dSeq) Filter.atTop
          (nhds (‖w‖ ^ (2 : ℕ)))
        exact (hCont.tendsto w).comp hDSeqTendsto
      have hWNormSqPos : 0 < ‖w‖ ^ (2 : ℕ) := by
        have hNormPos : 0 < ‖w‖ := norm_pos_iff.mpr hWNonzero
        positivity
      have hDeltaTendsto : Filter.Tendsto delta Filter.atTop (nhds (0 : ℝ)) := by
        have hDiv :
            Filter.Tendsto
              (fun k ↦
                problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 /
                  ‖dSeq k‖ ^ (2 : ℕ))
              Filter.atTop
              (nhds (0 / (‖w‖ ^ (2 : ℕ)))) := by
          exact hNumTendsto.div hDenomTendsto hWNormSqPos.ne'
        simpa [delta] using hDiv
      let step : ℕ → StepVector n := fun k ↦ delta k • dSeq k
      have hStepTendsto : Filter.Tendsto step Filter.atTop (nhds (0 : StepVector n)) := by
        have hSmul :
            Filter.Tendsto (fun k ↦ delta k • dSeq k) Filter.atTop (nhds ((0 : ℝ) • w)) := by
          exact hDeltaTendsto.smul hDSeqTendsto
        simpa [step, zero_smul] using hSmul
      have hResidualNormTendsto :
          Filter.Tendsto
            (fun k ↦ ‖cdtConstraintResidual c A (dStar + step k)‖)
            Filter.atTop
            (nhds ‖rStar‖) := by
        have hPointTendsto :
            Filter.Tendsto (fun k ↦ dStar + step k) Filter.atTop (nhds dStar) := by
          simpa [step] using (tendsto_const_nhds.add hStepTendsto)
        have hResidualCont : Continuous fun z : StepVector n ↦ ‖cdtConstraintResidual c A z‖ := by
          simpa [cdtConstraintResidual] using
            (continuous_const.add
              ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)).continuous)).norm
        change
          Filter.Tendsto ((fun z : StepVector n ↦ ‖cdtConstraintResidual c A z‖) ∘
            fun k ↦ dStar + step k) Filter.atTop (nhds ‖rStar‖)
        simpa [Function.comp, rStar] using (hResidualCont.tendsto dStar).comp hPointTendsto
      have hResidualEventually :
          ∀ᶠ k in Filter.atTop, ‖cdtConstraintResidual c A (dStar + step k)‖ < ξ := by
        exact hResidualNormTendsto.eventually (Iio_mem_nhds hResidualLt)
      let quad : StepVector n → ℝ := fun z ↦
        inner ℝ z (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) z)
      have hQuadTendsto :
          Filter.Tendsto (fun k ↦ quad (dSeq k)) Filter.atTop (nhds (quad w)) := by
        have hQuadCont : Continuous quad := by
          exact
            continuous_id.inner
              ((LinearMap.toContinuousLinearMap
                (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar))).continuous)
        change Filter.Tendsto (quad ∘ dSeq) Filter.atTop (nhds (quad w))
        exact (hQuadCont.tendsto w).comp hDSeqTendsto
      have hNegEventually :
          ∀ᶠ k in Filter.atTop, quad (dSeq k) < 0 := by
        simpa [quad, w] using hQuadTendsto.eventually (Iio_mem_nhds hNegW)
      have hConstraint0Eq :
          ∀ k, (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + step k).ofLp = 0 := by
        intro k
        calc
          (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + step k).ofLp
              =
                (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp +
                  delta k *
                    problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 -
                      delta k ^ (2 : ℕ) * ‖dSeq k‖ ^ (2 : ℕ) := by
                        simpa [step, dSeq, delta] using
                          cdtSquaredConstraintZero_ray_eq
                            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
                            dStar.ofLp (dSeq k).ofLp (delta k)
          _ = delta k *
                problem.linearizedConstraintPairing dStar.ofLp (dSeq k).ofLp 0 -
                  delta k ^ (2 : ℕ) * ‖dSeq k‖ ^ (2 : ℕ) := by
                rw [hTrustActiveSq, zero_add]
          _ = 0 := by
                dsimp [delta]
                have hDenomNe : ‖dSeq k‖ ^ (2 : ℕ) ≠ 0 := by
                  have hNormPos : 0 < ‖dSeq k‖ := norm_pos_iff.mpr (hDSeqNonzero k)
                  positivity
                field_simp [hDenomNe]
                ring
      have hEventually :
          ∀ᶠ k in Filter.atTop,
            ‖cdtConstraintResidual c A (dStar + step k)‖ < ξ ∧ quad (dSeq k) < 0 :=
        hResidualEventually.and hNegEventually
      rcases Filter.mem_atTop_sets.mp hEventually with ⟨k, hkTail⟩
      have hkBoth := hkTail k le_rfl
      rcases hkBoth with ⟨hkResidual, hkNeg⟩
      have hStepFeasible : dStar + step k ∈ cdtFeasibleSet Δ ξ c A := by
        rw [mem_cdtFeasibleSet_iff]
        constructor
        · have hConstraint0 := hConstraint0Eq k
          rw [cdtSquaredProblem_constraint_zero] at hConstraint0
          nlinarith [norm_nonneg (dStar + step k), hConstraintQualification.1]
        · exact le_of_lt hkResidual
      have hScaledNeg :
          inner ℝ (step k)
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (step k)) < 0 := by
        dsimp [step, quad] at hkNeg ⊢
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        have hDeltaSqPos : 0 < delta k ^ (2 : ℕ) := sq_pos_of_pos (hDeltaPos k)
        nlinarith
      have hObjectiveDiff :=
        shiftedObjectiveDifference_eq_constraintCorrections
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
          hB hOptimality (step k)
      have hObjectiveLt :
          cdtObjective B g (dStar + step k) < cdtObjective B g dStar := by
        rw [hMuZero, hConstraint0Eq k, hTrustActiveSq] at hObjectiveDiff
        have hObjectiveEq :
            cdtObjective B g (dStar + step k) - cdtObjective B g dStar =
              ((1 : ℝ) / 2) *
                inner ℝ (step k)
                  (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (step k)) := by
          have hObjectiveEq' := hObjectiveDiff
          ring_nf at hObjectiveEq'
          simpa [hMuZero, mul_comm, mul_left_comm, mul_assoc] using hObjectiveEq'
        have hHalfNeg :
            ((1 : ℝ) / 2) *
              inner ℝ (step k)
                (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (step k)) < 0 := by
          have hHalfPos : 0 < (1 : ℝ) / 2 := by norm_num
          nlinarith
        linarith
      have hMin := (isMinOn_iff.mp hSolutionData.2) (dStar + step k) hStepFeasible
      linarith
    · rcases hBranch with hBothActive | hOneActive
      · rcases hBothActive with ⟨hTrustActive, hResidualActive, hNoncollinear⟩
        -- The only unresolved branch is now isolated in a theorem-local helper.
        exact
          bothActiveNoncollinear_noTwoNegativeEigenvalues
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
            hB hConstraintQualification.1 hSolution hOptimality hH hij hiNeg hjNeg
            xInt hStrict0 hStrict1 hTrustActive hResidualActive hNoncollinear
      · rcases hOneActive with ⟨hNotBothActive, hActiveCase⟩
        rcases hActiveCase with hTrustActive | hResidualActive
        · exact hTrustOnly ⟨hTrustActive, by
            intro hResidualAlso
            exact hNotBothActive ⟨hTrustActive, hResidualAlso⟩⟩
        · have hTrustNotActive : ¬ ‖dStar‖ = Δ := by
            intro hTrustAlso
            exact hNotBothActive ⟨hTrustAlso, hResidualActive⟩
          exact
            residualActiveOneActive_noTwoNegativeEigenvalues
              (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
              (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
              hB hConstraintQualification.1 hSolution hOptimality hH hij hiNeg hjNeg
              xInt hStrict1 hResidualActive hTrustNotActive
  by_cases hTrustActive : ‖dStar‖ = Δ
  · by_cases hResidualActive : ‖rStar‖ = ξ
    · by_cases hCollinear : ∃ eta : ℝ, yStar = eta • dStar
      · rcases hCollinear with ⟨eta, hEta⟩
        -- The source collinear both-active branch is already closed by the dedicated helper.
        exact
          ((Matrix.hasAtMostOneNegativeEigenvalue_iff hH).1
            (hCollinearBranch hTrustActive hResidualActive hEta)) i j hij ⟨hiNeg, hjNeg⟩
      · exact hRemainingGeometry (Or.inl ⟨hTrustActive, hResidualActive, hCollinear⟩)
    · exact hRemainingGeometry
        (Or.inr
          ⟨by
              intro hBoth
              exact hResidualActive hBoth.2,
            Or.inl hTrustActive⟩)
  · by_cases hResidualActive : ‖rStar‖ = ξ
    · exact hRemainingGeometry
        (Or.inr
          ⟨by
              intro hBoth
              exact hTrustActive hBoth.1,
            Or.inr hResidualActive⟩)
    · have hTrustLe : ‖dStar‖ ≤ Δ :=
        (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1 |>.1
      have hResidualLe : ‖rStar‖ ≤ ξ :=
        (mem_cdtFeasibleSet_iff Δ ξ c A dStar).1 hSolutionData.1 |>.2
      have hTrustLt : ‖dStar‖ < Δ := by
        exact lt_of_le_of_ne hTrustLe hTrustActive
      have hResidualLt : ‖rStar‖ < ξ := by
        exact lt_of_le_of_ne hResidualLe hResidualActive
      have hLambdaZero : lambdaStar = 0 := by
        nlinarith [hOptimality.trustRegionComplementarity, hTrustLt]
      have hMuZero : muStar = 0 := by
        nlinarith [hOptimality.residualComplementarity, hResidualLt]
      have hTrustSqPos :
          0 < (cdtSquaredProblem B g A c Δ ξ).constraint 0 dStar.ofLp := by
        rw [cdtSquaredProblem_constraint_zero]
        nlinarith [norm_nonneg dStar, hTrustLt]
      have hResidualSqPos :
          0 < (cdtSquaredProblem B g A c Δ ξ).constraint 1 dStar.ofLp := by
        rw [cdtSquaredProblem_constraint_one]
        nlinarith [norm_nonneg rStar, hResidualLt]
      have hZeroNotActive :
          (0 : Fin 2) ∉ problem.activeConstraintIndexSet dStar.ofLp := by
        intro hActive
        rcases (problem.mem_activeConstraintIndexSet_iff dStar.ofLp 0).1 hActive with hEq | hIneq
        · change (0 : Fin 2).1 < (cdtSquaredProblem B g A c Δ ξ).eqCount at hEq
          simp [cdtSquaredProblem] at hEq
        · have hZero : problem.constraint 0 dStar.ofLp = 0 :=
            (problem.mem_activeIneqIndexSet_iff dStar.ofLp 0).1 hIneq |>.2
          exact hTrustSqPos.ne' hZero
      have hOneNotActive :
          (1 : Fin 2) ∉ problem.activeConstraintIndexSet dStar.ofLp := by
        intro hActive
        rcases (problem.mem_activeConstraintIndexSet_iff dStar.ofLp 1).1 hActive with hEq | hIneq
        · change (1 : Fin 2).1 < (cdtSquaredProblem B g A c Δ ξ).eqCount at hEq
          simp [cdtSquaredProblem] at hEq
        · have hZero : problem.constraint 1 dStar.ofLp = 0 :=
            (problem.mem_activeIneqIndexSet_iff dStar.ofLp 1).1 hIneq |>.2
          exact hResidualSqPos.ne' hZero
      let v0 : StepVector n := hH.eigenvectorBasis i
      have hWitnessNeg :
          inner ℝ v0
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) v0) < 0 := by
        simpa [v0] using
          negativeQuadraticOnEigenvectorPairCombination
            (H := cdtShiftedHessian B A lambdaStar muStar) (hH := hH) hij
            (a := 1) (b := 0) hiNeg hjNeg
            (by
              intro h
              exact one_ne_zero h.1)
      have hSeg0 :=
        problem.inactiveIneq_nonneg_on_small_segment
          dStar.ofLp v0.ofLp hxStar
          (cdtSquaredConstrainedProblem_hasConstraintGradientsAt
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp)
          (by
            change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (0 : Fin 2).1
            simp [cdtSquaredProblem])
          hZeroNotActive
      have hSeg1 :=
        problem.inactiveIneq_nonneg_on_small_segment
          dStar.ofLp v0.ofLp hxStar
          (cdtSquaredConstrainedProblem_hasConstraintGradientsAt
            (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ) dStar.ofLp)
          (by
            change (cdtSquaredProblem B g A c Δ ξ).eqCount ≤ (1 : Fin 2).1
            simp [cdtSquaredProblem])
          hOneNotActive
      rcases hSeg0 with ⟨δ0, hδ0Pos, hδ0Prop⟩
      rcases hSeg1 with ⟨δ1, hδ1Pos, hδ1Prop⟩
      let δ : ℝ := min δ0 δ1
      have hδPos : 0 < δ := by
        exact lt_min hδ0Pos hδ1Pos
      have hδMem0 : δ ∈ Set.Icc (0 : ℝ) δ0 := ⟨hδPos.le, min_le_left _ _⟩
      have hδMem1 : δ ∈ Set.Icc (0 : ℝ) δ1 := ⟨hδPos.le, min_le_right _ _⟩
      have hFeas0 :
          0 ≤ problem.constraint 0 (dStar.ofLp + δ • v0.ofLp) :=
        hδ0Prop δ hδMem0
      have hFeas1 :
          0 ≤ problem.constraint 1 (dStar.ofLp + δ • v0.ofLp) :=
        hδ1Prop δ hδMem1
      have hStepSquared : (dStar + δ • v0).ofLp ∈ cdtSquaredFeasibleSet Δ ξ c A := by
        refine ⟨?_, ?_⟩
        · have hTrustNonneg :
              0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 0 (dStar + δ • v0).ofLp := by
            change 0 ≤ problem.constraint 0 ((dStar + δ • v0).ofLp)
            simpa using hFeas0
          rw [cdtSquaredProblem_constraint_zero] at hTrustNonneg
          nlinarith
        · have hResidualNonneg :
              0 ≤ (cdtSquaredProblem B g A c Δ ξ).constraint 1 (dStar + δ • v0).ofLp := by
            change 0 ≤ problem.constraint 1 ((dStar + δ • v0).ofLp)
            simpa using hFeas1
          rw [cdtSquaredProblem_constraint_one] at hResidualNonneg
          nlinarith
      have hStepFeasible : dStar + δ • v0 ∈ cdtFeasibleSet Δ ξ c A := by
        exact
          (mem_cdtSquaredFeasibleSet_iff (A := A) (c := c) (Δ := Δ) (ξ := ξ)
            hConstraintQualification.1.le hξ (dStar + δ • v0).ofLp).1
            hStepSquared
      have hScaledNeg :
          inner ℝ (δ • v0)
            (Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) (δ • v0)) < 0 := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        have hδSqPos : 0 < δ ^ (2 : ℕ) := by
          positivity
        nlinarith [hWitnessNeg, hδSqPos]
      have hObjectiveDiff :=
        shiftedObjectiveDifference_eq_constraintCorrections
          (B := B) (g := g) (A := A) (c := c) (Δ := Δ) (ξ := ξ)
          (dStar := dStar) (lambdaStar := lambdaStar) (muStar := muStar)
          hB hOptimality (δ • v0)
      have hObjectiveLt :
          cdtObjective B g (dStar + δ • v0) < cdtObjective B g dStar := by
        have hScaledNegZero :
            inner ℝ (δ • v0) (Matrix.toEuclideanLin B (δ • v0)) < 0 := by
          simpa [hLambdaZero, hMuZero, cdtShiftedHessian] using hScaledNeg
        have hObjectiveDiffZero :
            cdtObjective B g (dStar + δ • v0) - cdtObjective B g dStar =
              ((1 : ℝ) / 2) * inner ℝ (δ • v0) (Matrix.toEuclideanLin B (δ • v0)) := by
          rw [hLambdaZero, hMuZero] at hObjectiveDiff
          simpa [cdtShiftedHessian] using hObjectiveDiff
        have hHalfPos : 0 < (1 : ℝ) / 2 := by
          norm_num
        linarith
      have hMin :=
        (isMinOn_iff.mp hSolutionData.2) (dStar + δ • v0) hStepFeasible
      linarith

end
