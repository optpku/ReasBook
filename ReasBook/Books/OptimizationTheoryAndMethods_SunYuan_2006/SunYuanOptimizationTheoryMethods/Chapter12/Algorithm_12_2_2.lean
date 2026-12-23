/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_2_extra_1
import ReasLib.Optimization.Problems.WilsonHanPowell.Iteration
import ReasLib.Optimization.Problems.WilsonHanPowell.Stage
import Mathlib.Tactic.Recall

noncomputable section

/-- The ambient primal space `ℝ^n` used in the Wilson-Han-Powell method. -/
abbrev WilsonHanPowellPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The multiplier space `ℝ^m` used in the Wilson-Han-Powell method. -/
abbrev WilsonHanPowellMultiplier (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The Hessian-approximation matrices `B_k ∈ ℝ^(n × n)` used in the Wilson-Han-Powell method. -/
abbrev WilsonHanPowellHessianApproximation (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The constraint Jacobian `A_k ∈ ℝ^(n × m)` with constraint gradients as columns. -/
abbrev WilsonHanPowellConstraintJacobian (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ

-- Semantic recall: `WilsonHanPowellSubproblem` is the Chapter 12 canonical owner for the SQP
-- Step-1 subproblem. Algorithm 12.2.2 specializes it to the equality-constrained case, so this
-- file keeps the source-facing stage formulas and exposes the chapter owner through a thin bridge.

/-- The Step-2 trial point obtained from the current iterate `x`, direction `d`, and trial
step size `α` is `x + α d`. -/
def wilsonHanPowellTrialPoint {n : ℕ}
    (x d : WilsonHanPowellPoint n) (α : ℝ) : WilsonHanPowellPoint n :=
  x + α • d

/-- Unfolding `wilsonHanPowellTrialPoint x d α` gives the source trial-point formula
`x + α d`. -/
theorem wilsonHanPowellTrialPoint_eq {n : ℕ}
    (x d : WilsonHanPowellPoint n) (α : ℝ) :
    wilsonHanPowellTrialPoint x d α = x + α • d := rfl

/-- The inexact line-search condition `(12.2.14)` written as an `ε`-optimality comparison
against every step length `β ∈ [0, δ]`. -/
def IsApproximatePenaltyStep {n : ℕ}
    (penaltyFunction : WilsonHanPowellPoint n → ℝ → ℝ)
    (x d : WilsonHanPowellPoint n) (σ δ α ε : ℝ) : Prop :=
  α ∈ Set.Icc (0 : ℝ) δ ∧
    ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) δ →
      penaltyFunction (wilsonHanPowellTrialPoint x d α) σ ≤
        penaltyFunction (wilsonHanPowellTrialPoint x d β) σ + ε

/-- Unfolding `IsApproximatePenaltyStep penaltyFunction x d σ δ α ε` gives the source Step-2
condition `(12.2.14)` in comparison form on `[0, δ]`. -/
theorem isApproximatePenaltyStep_iff {n : ℕ}
    (penaltyFunction : WilsonHanPowellPoint n → ℝ → ℝ)
    (x d : WilsonHanPowellPoint n) (σ δ α ε : ℝ) :
    IsApproximatePenaltyStep penaltyFunction x d σ δ α ε ↔
      α ∈ Set.Icc (0 : ℝ) δ ∧
        ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) δ →
          penaltyFunction (wilsonHanPowellTrialPoint x d α) σ ≤
            penaltyFunction (wilsonHanPowellTrialPoint x d β) σ + ε := Iff.rfl

/-- The `i`th constraint gradient column of a Jacobian matrix `A`. -/
def wilsonHanPowellConstraintGradient {n m : ℕ}
    (A : WilsonHanPowellConstraintJacobian n m) (i : Fin m) :
    WilsonHanPowellPoint n :=
  WithLp.toLp 2 fun j : Fin n ↦ A j i

/-- Evaluating `wilsonHanPowellConstraintGradient A i` at coordinate `j` returns the matrix
entry `A j i`. -/
theorem wilsonHanPowellConstraintGradient_apply {n m : ℕ}
    (A : WilsonHanPowellConstraintJacobian n m) (i : Fin m) (j : Fin n) :
    wilsonHanPowellConstraintGradient A i j = A j i := rfl

#check @_root_.wilsonHanPowellPenaltyProblem

/-- The Chapter 10 constraint map of `wilsonHanPowellPenaltyProblem objectiveFunction
constraintFunction` is exactly the recorded constraint vector `c(x)`. -/
@[simp] theorem wilsonHanPowellPenaltyProblem_constraintMap {n m : ℕ}
    (objectiveFunction : WilsonHanPowellPoint n → ℝ)
    (constraintFunction : WilsonHanPowellPoint n → WilsonHanPowellMultiplier m)
    (x : WilsonHanPowellPoint n) :
    (wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction).constraintMap x =
      constraintFunction x := by
  ext i
  rfl

/-- Because all constraints are equalities, the Chapter 10 violation vector of
`wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction` is exactly `c(x)`. -/
@[simp] theorem wilsonHanPowellPenaltyProblem_constraintViolation {n m : ℕ}
    (objectiveFunction : WilsonHanPowellPoint n → ℝ)
    (constraintFunction : WilsonHanPowellPoint n → WilsonHanPowellMultiplier m)
    (x : WilsonHanPowellPoint n) :
    c⁽-⁾[wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction] x =
      constraintFunction x := by
  ext i
  simp [wilsonHanPowellPenaltyProblem, StandardPenaltyProblem.constraintViolation]

/-- Evaluating the Chapter 10 exact-penalty owner on the equality-only Wilson-Han-Powell bridge
gives the source formula `f(x) + σ * ‖c(x)‖₁`. -/
@[simp] theorem wilsonHanPowellPenaltyProblem_nonsmoothExactPenalty_apply {n m : ℕ}
    (objectiveFunction : WilsonHanPowellPoint n → ℝ)
    (constraintFunction : WilsonHanPowellPoint n → WilsonHanPowellMultiplier m)
    (x : WilsonHanPowellPoint n) (σ : ℝ) :
    StandardPenaltyProblem.nonsmoothExactPenalty (wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction)
        (fun c ↦ c.l1Norm) σ x =
      objectiveFunction x + σ * ‖constraintFunction x‖₁ := by
  rw [StandardPenaltyProblem.nonsmoothExactPenalty_apply]
  change
    objectiveFunction x +
        σ *
          (c⁽-⁾[wilsonHanPowellPenaltyProblem objectiveFunction constraintFunction] x).l1Norm =
      objectiveFunction x + σ * ‖constraintFunction x‖₁
  rw [wilsonHanPowellPenaltyProblem_constraintViolation objectiveFunction constraintFunction x, EuclideanSpace.l1Norm_eq]

/-- The Lagrangian `L(x, λ) = f(x) + λᵀ c(x)` determined by the objective and constraints. -/
def wilsonHanPowellLagrangian {n m : ℕ}
    (objectiveFunction : WilsonHanPowellPoint n → ℝ)
    (constraintFunction : WilsonHanPowellPoint n → WilsonHanPowellMultiplier m)
    (x : WilsonHanPowellPoint n) (lam : WilsonHanPowellMultiplier m) : ℝ :=
  objectiveFunction x + dotProduct lam (constraintFunction x)

/-- Unfolding `wilsonHanPowellLagrangian objectiveFunction constraintFunction x lam` gives the
source Lagrangian formula `f(x) + λᵀ c(x)`. -/
theorem wilsonHanPowellLagrangian_eq {n m : ℕ}
    (objectiveFunction : WilsonHanPowellPoint n → ℝ)
    (constraintFunction : WilsonHanPowellPoint n → WilsonHanPowellMultiplier m)
    (x : WilsonHanPowellPoint n) (lam : WilsonHanPowellMultiplier m) :
    wilsonHanPowellLagrangian objectiveFunction constraintFunction x lam =
      objectiveFunction x + dotProduct lam (constraintFunction x) := rfl

/-- The stage-`k` quadratic objective from `(12.2.1)` built from the current gradient `g_k`
and Hessian approximation `B_k`. -/
def wilsonHanPowellStageObjective {n : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n) :
    WilsonHanPowellPoint n → ℝ :=
  fun d ↦
    dotProduct g d +
      (1 / 2 : ℝ) * dotProduct d (WithLp.toLp 2 (B.mulVec d.ofLp))

/-- Evaluating `wilsonHanPowellStageObjective g B d` gives the source quadratic model
`gᵀ d + (1 / 2) dᵀ B d`. -/
theorem wilsonHanPowellStageObjective_apply {n : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n)
    (d : WilsonHanPowellPoint n) :
    wilsonHanPowellStageObjective g B d =
      dotProduct g d +
        (1 / 2 : ℝ) * dotProduct d (WithLp.toLp 2 (B.mulVec d.ofLp)) := rfl

/-- The stage-`k` linearized constraint system from `(12.2.2)`-`(12.2.3)` built from the
current constraint value `c(x_k)` and Jacobian `A_k`. -/
def wilsonHanPowellStageFeasible {n m : ℕ}
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m) :
    WilsonHanPowellPoint n → Prop :=
  fun d ↦ c + WithLp.toLp 2 (A.transpose.mulVec d.ofLp) = 0

/-- Unfolding `wilsonHanPowellStageFeasible c A d` gives the source linearized constraint
equation `c + Aᵀ d = 0`. -/
theorem wilsonHanPowellStageFeasible_iff {n m : ℕ}
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m)
    (d : WilsonHanPowellPoint n) :
    wilsonHanPowellStageFeasible c A d ↔
      c + WithLp.toLp 2 (A.transpose.mulVec d.ofLp) = 0 := Iff.rfl

/-- The equality-constrained Step-1 quadratic subproblem built from the current stage data,
viewed through the chapter's canonical `WilsonHanPowellSubproblem` owner. -/
def wilsonHanPowellStageSubproblem {n m : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n)
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m) :
    WilsonHanPowellSubproblem n m 0 where
  B := B
  g := g.ofLp
  Aeq := A.transpose
  ceq := c.ofLp
  Aineq := 0
  cineq := 0

/-- Evaluating `wilsonHanPowellStageSubproblem g B c A` on a direction recovers the source
quadratic model `gᵀ d + (1 / 2) dᵀ B d`. -/
theorem wilsonHanPowellStageSubproblem_objective_eq {n m : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n)
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m)
    (d : WilsonHanPowellPoint n) :
    (wilsonHanPowellStageSubproblem g B c A).objective d.ofLp =
      wilsonHanPowellStageObjective g B d := rfl

/-- Membership in `wilsonHanPowellStageSubproblem g B c A` is exactly the source linearized
equality system `c + Aᵀ d = 0`; the inequality block is empty in Algorithm 12.2.2. -/
theorem wilsonHanPowellStageSubproblem_mem_iff {n m : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n)
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m)
    (d : WilsonHanPowellPoint n) :
    d.ofLp ∈ wilsonHanPowellStageSubproblem g B c A ↔
      wilsonHanPowellStageFeasible c A d := by
  simp only [WilsonHanPowellSubproblem.mem_iff, wilsonHanPowellStageSubproblem,
    Matrix.empty_mulVec, IsEmpty.forall_iff, and_true]
  constructor
  · intro h
    ext i
    simpa [add_comm] using congrArg (fun x : Fin m → ℝ ↦ x i) h
  · intro h
    ext i
    simpa [add_comm] using congrArg (fun x : WilsonHanPowellMultiplier m ↦ x i) h

/-- `IsStageSearchDirection g B c A d` means that `d` solves the equality-constrained
Wilson-Han-Powell subproblem determined by `g`, `B`, `c`, and `A`. This is the
`WilsonHanPowellPoint`-valued bridge to the chapter's canonical subproblem owner. -/
def IsStageSearchDirection {n m : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n)
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m)
    (d : WilsonHanPowellPoint n) : Prop :=
  (wilsonHanPowellStageSubproblem g B c A).IsSearchDirection d.ofLp

/-- Unfolding `IsStageSearchDirection g B c A d` gives the canonical Chapter 12
search-direction predicate for the equality-constrained stage subproblem. -/
theorem isStageSearchDirection_iff {n m : ℕ}
    (g : WilsonHanPowellPoint n)
    (B : WilsonHanPowellHessianApproximation n)
    (c : WilsonHanPowellMultiplier m)
    (A : WilsonHanPowellConstraintJacobian n m)
    (d : WilsonHanPowellPoint n) :
    IsStageSearchDirection g B c A d ↔
      (wilsonHanPowellStageSubproblem g B c A).IsSearchDirection d.ofLp := Iff.rfl

/-- The Step-4 normal matrix `Aᵀ * A` whose invertibility is needed for the source multiplier
update. -/
def wilsonHanPowellNormalMatrix {n m : ℕ}
    (A : WilsonHanPowellConstraintJacobian n m) : Matrix (Fin m) (Fin m) ℝ :=
  A.transpose * A

/-- Unfolding `wilsonHanPowellNormalMatrix A` gives the matrix product `Aᵀ * A`. -/
theorem wilsonHanPowellNormalMatrix_eq {n m : ℕ}
    (A : WilsonHanPowellConstraintJacobian n m) :
    wilsonHanPowellNormalMatrix A = A.transpose * A := rfl

/-- The Step-4 multiplier update
`λ = -((Aᵀ * A)⁻¹ * (Aᵀ * g))`, where the columns of `A` encode the constraint gradients at the
current iterate. -/
def wilsonHanPowellMultiplierUpdate {n m : ℕ}
    (A : WilsonHanPowellConstraintJacobian n m) (g : WilsonHanPowellPoint n) :
    WilsonHanPowellMultiplier m :=
  WithLp.toLp 2 (-(((wilsonHanPowellNormalMatrix A)⁻¹).mulVec (A.transpose.mulVec g)))

/-- Unfolding `wilsonHanPowellMultiplierUpdate A g` gives the source Step-4 formula
`-((Aᵀ * A)⁻¹ * (Aᵀ * g))`. -/
theorem wilsonHanPowellMultiplierUpdate_eq {n m : ℕ}
    (A : WilsonHanPowellConstraintJacobian n m) (g : WilsonHanPowellPoint n) :
    wilsonHanPowellMultiplierUpdate A g =
      WithLp.toLp 2
        (-(((wilsonHanPowellNormalMatrix A)⁻¹).mulVec (A.transpose.mulVec g))) := rfl

/-- The Step-4 quasi-Newton displacement is `s = α d`. -/
def wilsonHanPowellStepVector {n : ℕ}
    (d : WilsonHanPowellPoint n) (α : ℝ) : WilsonHanPowellPoint n :=
  α • d

/-- Unfolding `wilsonHanPowellStepVector d α` gives the source formula `s = α d`. -/
theorem wilsonHanPowellStepVector_eq {n : ℕ}
    (d : WilsonHanPowellPoint n) (α : ℝ) :
    wilsonHanPowellStepVector d α = α • d := rfl

/-- The Step-4 quasi-Newton gradient difference is
`∇ₓ L(xNext, λ) - ∇ₓ L(x, λ)`. -/
def wilsonHanPowellGradientDifference {n m : ℕ}
    (lagrangianGradient :
      WilsonHanPowellPoint n → WilsonHanPowellMultiplier m → WilsonHanPowellPoint n)
    (x xNext : WilsonHanPowellPoint n) (lam : WilsonHanPowellMultiplier m) :
    WilsonHanPowellPoint n :=
  lagrangianGradient xNext lam - lagrangianGradient x lam

/-- Unfolding `wilsonHanPowellGradientDifference lagrangianGradient x xNext lam` gives the
source formula `∇ₓ L(xNext, λ) - ∇ₓ L(x, λ)`. -/
theorem wilsonHanPowellGradientDifference_eq {n m : ℕ}
    (lagrangianGradient :
      WilsonHanPowellPoint n → WilsonHanPowellMultiplier m → WilsonHanPowellPoint n)
    (x xNext : WilsonHanPowellPoint n) (lam : WilsonHanPowellMultiplier m) :
    wilsonHanPowellGradientDifference lagrangianGradient x xNext lam =
      lagrangianGradient xNext lam - lagrangianGradient x lam := rfl

#check @_root_.WilsonHanPowellMethod

/-- A `WilsonHanPowellMethod` coerces to its primal iterate sequence `k ↦ x_k`. -/
instance {n m : ℕ} :
    CoeFun (WilsonHanPowellMethod n m) (fun _ ↦ ℕ → WilsonHanPowellPoint n) where
  coe method := method.iterate

#check @_root_.WilsonHanPowellMethod.objectiveValueAt

#check @_root_.WilsonHanPowellMethod.gradientAt

#check @_root_.WilsonHanPowellMethod.constraintValueAt

#check @_root_.WilsonHanPowellMethod.constraintJacobianAt

#check @_root_.WilsonHanPowellMethod.toStandardPenaltyProblem

#check @_root_.WilsonHanPowellMethod.subproblemObjective

#check @_root_.WilsonHanPowellMethod.subproblemFeasible

#check @_root_.WilsonHanPowellMethod.subproblemAt

#check @_root_.WilsonHanPowellMethod.isSearchDirectionAt

recall _root_.WilsonHanPowellMethod.toStandardPenaltyProblem_constraintMap {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (x : WilsonHanPowellPoint n) :
    method.toStandardPenaltyProblem.constraintMap x = method.constraintFunction x

recall _root_.WilsonHanPowellMethod.toStandardPenaltyProblem_constraintViolation {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (x : WilsonHanPowellPoint n) :
    c⁽-⁾[method.toStandardPenaltyProblem] x = method.constraintFunction x

recall _root_.WilsonHanPowellMethod.toStandardPenaltyProblem_nonsmoothExactPenalty_apply {n m : ℕ} (method : WilsonHanPowellMethod n m)
    (x : WilsonHanPowellPoint n) (σ : ℝ) :
    method.toStandardPenaltyProblem.nonsmoothExactPenalty (fun c ↦ c.l1Norm) σ x =
      method.objectiveFunction x + σ * ‖method.constraintFunction x‖₁

recall _root_.WilsonHanPowellMethod.objectiveGradient_hasGradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) (hk : 1 ≤ k) :
    HasGradientAt
      method.objectiveFunction
      (method.objectiveGradient k)
      (method.iterate k)

recall _root_.WilsonHanPowellMethod.constraintJacobian_hasGradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (k : ℕ) (hk : 1 ≤ k) (i : Fin m) :
    HasGradientAt
      (fun y : WilsonHanPowellPoint n ↦ method.constraintFunction y i)
      (wilsonHanPowellConstraintGradient
        (method.constraintJacobian k) i)
      (method.iterate k)

recall _root_.WilsonHanPowellMethod.lagrangianGradient_hasGradientAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m)
    (k : ℕ) (hk : 1 ≤ k) (lam : WilsonHanPowellMultiplier m) :
    HasGradientAt
      (fun y : WilsonHanPowellPoint n ↦
        wilsonHanPowellLagrangian
          method.objectiveFunction
          method.constraintFunction
          y
          lam)
      (method.lagrangianGradient k lam)
      (method.iterate k)

#check @_root_.WilsonHanPowellMethod.terminatedAt

recall _root_.WilsonHanPowellMethod.terminatedAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.terminatedAt k ↔ ‖method.direction k‖ ≤ method.tolerance

#check @_root_.WilsonHanPowellMethod.direction_solution_at

recall _root_.WilsonHanPowellMethod.subproblemObjective_eq_stageObjective {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.subproblemObjective k =
      wilsonHanPowellStageObjective
        (method.gradientAt k)
        (method.hessianApproximation k)

recall _root_.WilsonHanPowellMethod.subproblemFeasible_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ)
    (d : WilsonHanPowellPoint n) :
    method.subproblemFeasible k d ↔
      wilsonHanPowellStageFeasible
        (method.constraintValueAt k)
        (method.constraintJacobianAt k)
        d

recall _root_.WilsonHanPowellMethod.subproblemAt_objective_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) (d : WilsonHanPowellPoint n) :
    (method.subproblemAt k).objective d.ofLp = method.subproblemObjective k d

recall _root_.WilsonHanPowellMethod.mem_subproblemAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) (d : WilsonHanPowellPoint n) :
    d.ofLp ∈ method.subproblemAt k ↔ method.subproblemFeasible k d

recall _root_.WilsonHanPowellMethod.isSearchDirectionAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.isSearchDirectionAt k ↔
      WilsonHanPowellSubproblem.IsSearchDirection (method.subproblemAt k) (method.direction k).ofLp

recall _root_.WilsonHanPowellMethod.direction_mem_subproblemAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    (method.direction k).ofLp ∈ method.subproblemAt k

recall _root_.WilsonHanPowellMethod.direction_minimizes_subproblemAt {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k) :
    IsMinOn
      (method.subproblemAt k)
      (WilsonHanPowellSubproblem.feasibleSet (method.subproblemAt k))
      (method.direction k).ofLp

#check @_root_.WilsonHanPowellMethod.approximatePenaltyStepAt

recall _root_.WilsonHanPowellMethod.approximatePenaltyStepAt_iff {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.approximatePenaltyStepAt k ↔
      IsApproximatePenaltyStep
        (fun x σ ↦
          method.toStandardPenaltyProblem.nonsmoothExactPenalty (fun c ↦ c.l1Norm) σ x)
        (method.iterate k)
        (method.direction k)
        method.sigma
        method.delta
        (method.stepSize k)
        (method.lineSearchError k)

#check @_root_.WilsonHanPowellMethod.stepVectorAt

recall _root_.WilsonHanPowellMethod.stepVectorAt_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.stepVectorAt k =
      wilsonHanPowellStepVector (method.direction k) (method.stepSize k)

#check @_root_.WilsonHanPowellMethod.gradientDifferenceAt

recall _root_.WilsonHanPowellMethod.gradientDifferenceAt_eq {n m : ℕ}
    (method : WilsonHanPowellMethod n m) (k : ℕ) :
    method.gradientDifferenceAt k =
      method.lagrangianGradient (k + 1) (method.multiplier (k + 1)) -
        method.lagrangianGradient k (method.multiplier (k + 1))

#check @_root_.WilsonHanPowellMethod.approximatePenaltyStep_at

recall _root_.WilsonHanPowellMethod.iterate_succ_eq_trialPoint {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.iterate (k + 1) =
      wilsonHanPowellTrialPoint
        (method.iterate k)
        (method.direction k)
        (method.stepSize k)

recall _root_.WilsonHanPowellMethod.multiplierUpdateMatrix_isUnit_at {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    IsUnit (wilsonHanPowellNormalMatrix (method.constraintJacobianAt (k + 1)))

recall _root_.WilsonHanPowellMethod.multiplier_succ_eq_update {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.multiplier (k + 1) =
      wilsonHanPowellMultiplierUpdate
        (method.constraintJacobianAt (k + 1))
        (method.gradientAt (k + 1))

recall _root_.WilsonHanPowellMethod.hessianApproximation_succ_eq_update {n m : ℕ}
    (method : WilsonHanPowellMethod n m) {k : ℕ} (hk : 1 ≤ k)
    (hcont : ¬ method.terminatedAt k) :
    method.hessianApproximation (k + 1) =
      method.quasiNewtonUpdate
        (method.hessianApproximation k)
        (method.stepVectorAt k)
        (method.gradientDifferenceAt k)

#print axioms wilsonHanPowellTrialPoint
#print axioms wilsonHanPowellConstraintGradient
#print axioms wilsonHanPowellPenaltyProblem
#print axioms wilsonHanPowellLagrangian
#print axioms wilsonHanPowellStageObjective
#print axioms wilsonHanPowellStageFeasible
#print axioms wilsonHanPowellNormalMatrix
#print axioms wilsonHanPowellMultiplierUpdate
#print axioms wilsonHanPowellStepVector
#print axioms wilsonHanPowellGradientDifference
