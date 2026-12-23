/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1
import ReasLib.Optimization.EqualityConstrained.VariableElimination
import Mathlib.Tactic.Recall

noncomputable section

section Chapter11Algorithm1121

variable {basicDim nonbasicDim : ℕ}

local notation "BasicPoint" => EuclideanSpace ℝ (Fin basicDim)
local notation "NonbasicPoint" => EuclideanSpace ℝ (Fin nonbasicDim)
local notation "Point" => BasicPoint × NonbasicPoint

-- Semantic recall: `lean_leansearch` surfaced only generic gradient infrastructure and no
-- canonical mathlib owner for the variable-elimination iteration from Section 11.2. Following
-- nearby Chapter 11 algorithm files, this item keeps an explicit iteration-data owner. The
-- primitive split-space owner is the elimination graph point `x_N ↦ (φ x_N, x_N)`, from which
-- the reduced feasible set, reduced objective, and Step 4 update are derived.

/-- The point on the elimination graph over `x_N`, namely `(φ x_N, x_N)`. -/
def variableEliminationGraphPoint
    (φ : NonbasicPoint → BasicPoint) (xN : NonbasicPoint) : Point :=
  (φ xN, xN)

/-- The basic component of `variableEliminationGraphPoint φ xN` is `φ x_N`. -/
@[simp] theorem variableEliminationGraphPoint_fst
    (φ : NonbasicPoint → BasicPoint) (xN : NonbasicPoint) :
    (variableEliminationGraphPoint φ xN).1 = φ xN :=
  rfl

/-- The nonbasic component of `variableEliminationGraphPoint φ xN` is `x_N`. -/
@[simp] theorem variableEliminationGraphPoint_snd
    (φ : NonbasicPoint → BasicPoint) (xN : NonbasicPoint) :
    (variableEliminationGraphPoint φ xN).2 = xN :=
  rfl

#check @_root_.variableEliminationUpdate

/-- The basic component of `variableEliminationUpdate φ xN dBar α` is
`φ (xN + α • d̄)`. -/
@[simp] theorem variableEliminationUpdate_fst
    (φ : NonbasicPoint → BasicPoint) (xN dBar : NonbasicPoint) (α : ℝ) :
    (variableEliminationUpdate φ xN dBar α).1 = φ (xN + α • dBar) :=
  rfl

/-- The nonbasic component of `variableEliminationUpdate φ xN dBar α` is
`x_N + α • d̄`. -/
@[simp] theorem variableEliminationUpdate_snd
    (φ : NonbasicPoint → BasicPoint) (xN dBar : NonbasicPoint) (α : ℝ) :
    (variableEliminationUpdate φ xN dBar α).2 = xN + α • dBar :=
  rfl

#check @_root_.variableEliminationReducedFeasibleSet

/-- Membership in `variableEliminationReducedFeasibleSet feasibleSet φ` means that the split point
`(φ x_N, x_N)` is feasible. -/
@[simp] theorem mem_variableEliminationReducedFeasibleSet_iff
    (feasibleSet : Set Point) (φ : NonbasicPoint → BasicPoint) (xN : NonbasicPoint) :
    xN ∈ variableEliminationReducedFeasibleSet feasibleSet φ ↔
      (φ xN, xN) ∈ feasibleSet :=
  Iff.rfl

#check @_root_.variableEliminationReducedObjective

/-- Unfolding `variableEliminationReducedObjective objective φ` gives the reduced objective value
at the split point `(φ x_N, x_N)`. -/
@[simp] theorem variableEliminationReducedObjective_eq
    (objective : Point → ℝ) (φ : NonbasicPoint → BasicPoint) (xN : NonbasicPoint) :
    variableEliminationReducedObjective objective φ xN =
      objective (φ xN, xN) :=
  rfl

#check @_root_.variableEliminationLineSearchDomain

/-- Membership in `variableEliminationLineSearchDomain feasibleSet φ x_N d̄` means that the step
size is positive and its Step 4 trial point stays reduced-feasible. -/
@[simp] theorem mem_variableEliminationLineSearchDomain_iff
    (feasibleSet : Set Point) (φ : NonbasicPoint → BasicPoint)
    (xN dBar : NonbasicPoint) (α : ℝ) :
    α ∈ variableEliminationLineSearchDomain feasibleSet φ xN dBar ↔
      0 < α ∧ xN + α • dBar ∈ variableEliminationReducedFeasibleSet feasibleSet φ :=
  mem_feasiblePointLineSearchDomain_iff
    xN
    dBar
    (variableEliminationReducedFeasibleSet feasibleSet φ)
    α

/-- The Step 4 exact reduced-space line-search condition is the Chapter 11 feasible-point exact
line search on the reduced objective and reduced feasible set. -/
theorem variableEliminationExactLineSearch_iff
    (objective : Point → ℝ) (feasibleSet : Set Point) (φ : NonbasicPoint → BasicPoint)
    (xN dBar : NonbasicPoint) (α : ℝ) :
    FeasiblePointExactLineSearch
        (variableEliminationReducedObjective objective φ)
        (variableEliminationReducedFeasibleSet feasibleSet φ)
        xN
        dBar
        α ↔
      IsFeasibleDirectionAt
          (variableEliminationReducedFeasibleSet feasibleSet φ)
          xN
          dBar ∧
        α ∈ variableEliminationLineSearchDomain feasibleSet φ xN dBar ∧
          IsMinOn
            (fun a : ℝ ↦ objective (φ (xN + a • dBar), xN + a • dBar))
            (variableEliminationLineSearchDomain feasibleSet φ xN dBar)
            α := by
  constructor
  · intro h
    rcases
        (feasiblePointExactLineSearch_iff
          (variableEliminationReducedObjective objective φ)
          (variableEliminationReducedFeasibleSet feasibleSet φ)
          xN
          dBar
          α).1 h with
      ⟨hDirection, hAlpha, hMinOn⟩
    refine ⟨hDirection, ?_, ?_⟩
    · simpa [variableEliminationLineSearchDomain] using! hAlpha
    · simpa [variableEliminationReducedObjective, variableEliminationGraphPoint,
        variableEliminationLineSearchDomain] using! hMinOn
  · rintro ⟨hDirection, hAlpha, hMinOn⟩
    exact
      (feasiblePointExactLineSearch_iff
        (variableEliminationReducedObjective objective φ)
        (variableEliminationReducedFeasibleSet feasibleSet φ)
        xN
        dBar
        α).2
        ⟨hDirection,
          by simpa [variableEliminationLineSearchDomain] using! hAlpha,
          by
            simpa [variableEliminationReducedObjective,
              variableEliminationGraphPoint, variableEliminationLineSearchDomain] using! hMinOn⟩

/-- `variableEliminationStepTwoSpec objective constraint x A_B A_N λ g̃` states that `A_B` and
`A_N` are the Step 2 transpose Jacobian blocks of `∂ c(x)ᵀ / ∂ x`, `λ` satisfies the multiplier
equation `(11.2.12)`, and `g̃` is the reduced-gradient residual from `(11.2.11)` in split
coordinates at `x = (x_B, x_N)`. -/
def variableEliminationStepTwoSpec
    (objective : Point → ℝ) (constraint : Point → BasicPoint) (x : Point)
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : BasicPoint) (gTilde : NonbasicPoint) : Prop :=
  AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
    AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
    partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
      Matrix.toEuclideanLin AB lam ∧
    gTilde =
      partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
        Matrix.toEuclideanLin AN lam

/-- Unfolding `variableEliminationStepTwoSpec` gives the Step 2 Jacobian-block equalities and the
formulas `(11.2.12)` and `(11.2.11)` at the current split point. -/
theorem variableEliminationStepTwoSpec_iff
    (objective : Point → ℝ) (constraint : Point → BasicPoint) (x : Point)
    (AB : Matrix (Fin basicDim) (Fin basicDim) ℝ)
    (AN : Matrix (Fin nonbasicDim) (Fin basicDim) ℝ)
    (lam : BasicPoint) (gTilde : NonbasicPoint) :
    variableEliminationStepTwoSpec objective constraint x AB AN lam gTilde ↔
      AB = (constraintJacobianB (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        AN = (constraintJacobianN (fun xB xN ↦ constraint (xB, xN)) x.1 x.2).transpose ∧
        partialGradientB (fun xB xN ↦ objective (xB, xN)) x.1 x.2 =
          Matrix.toEuclideanLin AB lam ∧
        gTilde =
          partialGradientN (fun xB xN ↦ objective (xB, xN)) x.1 x.2 -
            Matrix.toEuclideanLin AN lam :=
  Iff.rfl

#check @_root_.VariableEliminationMethod

namespace VariableEliminationMethod

local notation "Method" => @_root_.VariableEliminationMethod basicDim nonbasicDim

/-- `method` can be evaluated as its iterate sequence `x_k`. -/
instance : CoeFun (@_root_.VariableEliminationMethod basicDim nonbasicDim)
    (fun _ ↦ ℕ → Point) where
  coe method := method.iterate

/-- Evaluating `method` as a function returns its iterate sequence. -/
@[simp] theorem coe_apply
    (method : Method) (k : ℕ) :
    method k = method.iterate k :=
  rfl

#check @_root_.VariableEliminationMethod.graphPoint

#check @_root_.VariableEliminationMethod.graphPoint_eq

#check @_root_.VariableEliminationMethod.reducedFeasibleSet

#check @_root_.VariableEliminationMethod.mem_reducedFeasibleSet_iff

#check @_root_.VariableEliminationMethod.reducedObjective

#check @_root_.VariableEliminationMethod.reducedObjective_eq

#check @_root_.VariableEliminationMethod.lineSearchDomain

#check @_root_.VariableEliminationMethod.mem_lineSearchDomain_iff

#check @_root_.VariableEliminationMethod.update

#check @_root_.VariableEliminationMethod.update_eq

#check @_root_.VariableEliminationMethod.terminatedAt

#check @_root_.VariableEliminationMethod.terminatedAt_iff

#check @_root_.VariableEliminationMethod.active_succ_iff_not_terminatedAt

#check @_root_.VariableEliminationMethod.constraint_eq_zero_iff

#check @_root_.VariableEliminationMethod.constraint_graph_eq_zero

#check @_root_.VariableEliminationMethod.iterate_fst_eq_phi_of_active

#check @_root_.VariableEliminationMethod.iterate_eq_graphPoint_of_active

#check @_root_.VariableEliminationMethod.constraint_iterate_eq_zero_of_active

recall _root_.VariableEliminationMethod.stepTwoSpec_of_active (method : Method) {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    variableEliminationStepTwoSpec
      method.objective
      method.constraint
      (method.iterate k)
      (method.basicJacobian k)
      (method.nonbasicJacobian k)
      (method.multiplier k)
      (method.reducedGradient k)

#check @_root_.VariableEliminationMethod.reducedGradient_eq_of_active

#check @_root_.VariableEliminationMethod.iterate_one_mem_feasibleSet

#check @_root_.VariableEliminationMethod.direction_spec_of_active_succ
example (method : Method) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    IsFeasibleDescentDirection
      method.reducedObjective
      (method.iterate k).2
      method.reducedFeasibleSet
      (method.direction k) := by
  apply _root_.VariableEliminationMethod.direction_spec_of_active_succ <;> assumption

#check @_root_.VariableEliminationMethod.direction_descent_of_active_succ

#check @_root_.VariableEliminationMethod.direction_gradient_descent_of_active_succ

#check @_root_.VariableEliminationMethod.stepSize_spec_of_active_succ
example (method : Method) {k : ℕ} (hk : 1 ≤ k)
    (hactive : method.active (k + 1)) :
    FeasiblePointExactLineSearch
      method.reducedObjective
      method.reducedFeasibleSet
      (method.iterate k).2
      (method.direction k)
      (method.stepSize k) := by
  apply _root_.VariableEliminationMethod.stepSize_spec_of_active_succ <;> assumption

#check @_root_.VariableEliminationMethod.stepSize_pos_of_active_succ

#check @_root_.VariableEliminationMethod.iterate_succ_eq_update

end VariableEliminationMethod

#print axioms variableEliminationUpdate
#print axioms variableEliminationReducedFeasibleSet
#print axioms variableEliminationReducedObjective

end Chapter11Algorithm1121
