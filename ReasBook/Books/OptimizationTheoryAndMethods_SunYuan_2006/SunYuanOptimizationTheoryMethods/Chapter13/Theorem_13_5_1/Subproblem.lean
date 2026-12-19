/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import SunYuanOptimizationTheoryMethods.EuclideanData
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr

noncomputable section

public section

variable {m n : ℕ}

/-- The Euclidean CDT step space `ℝ^n`, formalized as `EuclideanSpace ℝ (Fin n)`. -/
abbrev StepVector (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Euclidean CDT residual space `ℝ^m`, formalized as `EuclideanSpace ℝ (Fin m)`. -/
abbrev ConstraintVector (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The CDT quadratic model `d ↦ ⟪g, d⟫ + (1 / 2) ⟪d, B d⟫` from `(13.5.1)`. -/
def cdtObjective (B : MatrixN n) (g : StepVector n) (d : StepVector n) : ℝ :=
  inner ℝ g d + ((1 : ℝ) / 2) * inner ℝ d (Matrix.toEuclideanLin B d)

/-- The affine linearized constraint residual `c + Aᵀ d` from `(13.5.3)`. -/
def cdtConstraintResidual
    (c : ConstraintVector m) (A : JacobianMatrix n m) (d : StepVector n) : ConstraintVector m :=
  c + Matrix.toEuclideanLin A.transpose d

/-- The feasible set of the CDT subproblem is given by the trust-region bound `‖d‖ ≤ Δ` and
the linearized-constraint bound `‖c + Aᵀ d‖ ≤ ξ`, both on the Euclidean `ℓ2` surface. -/
def cdtFeasibleSet
    (Δ ξ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) : Set (StepVector n) :=
  {d | ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ}

/-- Membership in `cdtFeasibleSet Δ ξ c A` is exactly the pair of source norm constraints. -/
theorem mem_cdtFeasibleSet_iff
    (Δ ξ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) (d : StepVector n) :
    d ∈ cdtFeasibleSet Δ ξ c A ↔ ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ ≤ ξ := Iff.rfl

/-- A step solves the CDT subproblem when it is feasible and minimizes the CDT quadratic model on
the feasible set. This is the source-facing solution owner, built from the canonical mathlib
predicate `IsMinOn`. -/
def IsCdtSolution
    (B : MatrixN n) (g : StepVector n) (A : JacobianMatrix n m) (c : ConstraintVector m)
    (Δ ξ : ℝ) (d : StepVector n) : Prop :=
  d ∈ cdtFeasibleSet Δ ξ c A ∧ IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d

/-- Unfolding `IsCdtSolution B g A c Δ ξ d` gives feasibility together with global minimization of
the CDT quadratic model on the feasible set. -/
theorem isCdtSolution_iff_mem_cdtFeasibleSet_and_isMinOn
    (B : MatrixN n) (g : StepVector n) (A : JacobianMatrix n m) (c : ConstraintVector m)
    (Δ ξ : ℝ) (d : StepVector n) :
    IsCdtSolution B g A c Δ ξ d ↔
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        IsMinOn (cdtObjective B g) (cdtFeasibleSet Δ ξ c A) d :=
  Iff.rfl

/-- The set of linearized-constraint norms attained on the trust region `‖d‖ ≤ Δ`. -/
def cdtResidualNormValues
    (Δ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) : Set ℝ :=
  {t | ∃ d : StepVector n, ‖d‖ ≤ Δ ∧ ‖cdtConstraintResidual c A d‖ = t}

/-- The residual threshold `ξ_min` appearing in `(13.5.10)`, formalized as the infimum of
attained residual norms `‖c + Aᵀ d‖` over the trust region `‖d‖ ≤ Δ`. -/
def cdtXiMin (Δ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) : ℝ :=
  sInf (cdtResidualNormValues Δ c A)

/-- The source standing assumption `(13.5.10)`: positive trust-region radius together with a
strictly larger residual bound than the trust-region minimum residual. -/
def IsCdtConstraintQualified
    (Δ ξ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) : Prop :=
  0 < Δ ∧ cdtXiMin Δ c A < ξ

/-- Expanding `IsCdtConstraintQualified Δ ξ c A` recovers the two inequalities from `(13.5.10)`. -/
theorem isCdtConstraintQualified_iff
    (Δ ξ : ℝ) (c : ConstraintVector m) (A : JacobianMatrix n m) :
    IsCdtConstraintQualified Δ ξ c A ↔ 0 < Δ ∧ cdtXiMin Δ c A < ξ :=
  Iff.rfl
