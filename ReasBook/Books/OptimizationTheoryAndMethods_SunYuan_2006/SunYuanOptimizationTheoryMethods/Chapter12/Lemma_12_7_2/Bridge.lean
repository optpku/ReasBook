/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_2
import SunYuanOptimizationTheoryMethods.Chapter12.Algorithm_12_7_1
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem

noncomputable section

section Chapter12Lemma1272Bridge

variable {n m : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Multiplier (m : ℕ) := LagrangeNewtonMultiplier m
private abbrev PseudoinverseMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- The Step-3 smooth exact penalty trial model `(12.7.6)` for Algorithm 12.7.1, written in
the normalized trial parameter `α ∈ [0, 1]` with trial step `β = trialStep`. -/
def smoothExactPenaltyTrialPath
    (problem : EqualityConstrainedProblem n m)
    (Aplus : Point n → PseudoinverseMatrix m n)
    (x d : Point n) (trialStep σ α : ℝ) : ℝ :=
  let xTrial := x + trialStep • d
  let xAlpha := x + (α * trialStep) • d
  let lambdaX := fletcherMultiplierEstimate1023 problem.objective Aplus x
  let lambdaTrial := fletcherMultiplierEstimate1023 problem.objective Aplus xTrial
  problem.objective xAlpha -
    dotProduct (lambdaX + α • (lambdaTrial - lambdaX)) (problem.constraintVector xAlpha) +
    ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector xAlpha‖ ^ (2 : ℕ)

/-- Unfolding `smoothExactPenaltyTrialPath` gives the Powell-Yuan Step-3 model `(12.7.6)`. -/
theorem smoothExactPenaltyTrialPath_eq
    (problem : EqualityConstrainedProblem n m)
    (Aplus : Point n → PseudoinverseMatrix m n)
    (x d : Point n) (trialStep σ α : ℝ) :
    smoothExactPenaltyTrialPath problem Aplus x d trialStep σ α =
      let xTrial := x + trialStep • d
      let xAlpha := x + (α * trialStep) • d
      let lambdaX := fletcherMultiplierEstimate1023 problem.objective Aplus x
      let lambdaTrial := fletcherMultiplierEstimate1023 problem.objective Aplus xTrial
      problem.objective xAlpha -
        dotProduct (lambdaX + α • (lambdaTrial - lambdaX)) (problem.constraintVector xAlpha) +
        ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector xAlpha‖ ^ (2 : ℕ) := rfl

/-- The Step-3 admissibility condition `(12.7.7)` for a penalty parameter `σ` at stage
`(k, i)`. -/
def satisfiesSmoothExactPenaltySlopeCondition
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (k i : ℕ) (σ : ℝ) : Prop :=
  method.phiDerivAtZero k i ≤
      -((1 / 2 : ℝ) *
          (inner ℝ
              (method.searchDirection k)
              (method.hessianOperator k (method.searchDirection k)) +
            σ * ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ∧
    -((1 / 2 : ℝ) *
        (inner ℝ (method.searchDirection k) (method.hessianOperator k (method.searchDirection k)) +
          σ * ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ≤
      -((1 / 4 : ℝ) * σ * ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))

/-- Unfolding `satisfiesSmoothExactPenaltySlopeCondition` gives the source inequality
`(12.7.7)`. -/
theorem satisfiesSmoothExactPenaltySlopeCondition_iff
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (k i : ℕ) (σ : ℝ) :
    satisfiesSmoothExactPenaltySlopeCondition problem method k i σ ↔
      method.phiDerivAtZero k i ≤
          -((1 / 2 : ℝ) *
              (inner ℝ (method.searchDirection k)
                  (method.hessianOperator k (method.searchDirection k)) +
                σ * ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ∧
        -((1 / 2 : ℝ) *
            (inner ℝ (method.searchDirection k)
                (method.hessianOperator k (method.searchDirection k)) +
              σ * ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ≤
          -((1 / 4 : ℝ) * σ * ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ)) := Iff.rfl

/-- `IsSmoothExactPenaltyMethodFor problem method` records that the Section 12.7 algorithm data
of `method` come from the fixed equality-constrained problem `(12.7.4)`-`(12.7.5)`: the
recorded Step-2 subproblem objective agrees with `problem`, the stagewise constraint values are
`problem.constraintVector (x_k)`, the Step-3 trial model agrees with the smooth exact penalty
approximation `(12.7.6)` built from Fletcher's multiplier estimate `(10.1.23)`, the recorded
admissible penalty parameters are exactly those satisfying `(12.7.7)`, and the recorded SQP
Jacobian agrees with `problem.constraintGradientCombination`. This bridge only records the
problem/method compatibility data; the thinner source-facing Step-3 penalty bridge
`SourcePenaltyParameterRunFor` and the stronger helper owner `SmoothExactPenaltyMethodRunFor`
record the live penalty-parameter semantics used later in Lemma 12.7.2. -/
def IsSmoothExactPenaltyMethodFor
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m) : Prop :=
  ∃ pseudoinverseField : Point n → PseudoinverseMatrix m n,
    isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField ∧
    (∀ k : ℕ, ∀ d : Point n,
      (method.sqpSubproblem k).objective d.ofLp =
        sqpSubproblemObjective
          (gradient problem.objective (method.iterate k))
          (method.hessianOperator k)
          d) ∧
    (∀ k : ℕ,
      method.constraintValue k = problem.constraintVector (method.iterate k)) ∧
    (∀ k i : ℕ, ∀ α : ℝ,
      method.phi k i (α * method.beta k i) =
        smoothExactPenaltyTrialPath
          problem
          pseudoinverseField
          (method.iterate k)
          (method.searchDirection k)
          (method.beta k i)
          (method.sigma k i)
          α) ∧
    (∀ k i : ℕ, ∀ σ : ℝ,
      method.sigmaCondition k i σ ↔
        satisfiesSmoothExactPenaltySlopeCondition problem method k i σ) ∧
    (∀ x : Point n, ∀ lam : Multiplier m,
      method.constraintJacobian x lam = problem.constraintGradientCombination x lam)

/-- A `SourcePenaltyParameterRunFor problem method` is the thin source-facing Step-3 bridge used
by Lemma 12.7.2. Besides the basic problem-compatibility owner
`IsSmoothExactPenaltyMethodFor problem method`, it records only the positivity of the live
stage-start source penalty parameter `σ_(k,0)` on every nonterminated stage. The genuine live
source penalty sequence itself is read through `sourcePenaltyParameter` together with
`IsSourcePenaltyParameterIndex`, which on active stages observes only the accepted Step-3
penalty parameter. -/
structure SourcePenaltyParameterRunFor
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m) : Prop where
  isFor : IsSmoothExactPenaltyMethodFor problem method
  sigma_zero_pos_of_live :
    ∀ k : ℕ, 1 ≤ k → ¬ method.terminatedAt k → 0 < method.sigma k 0

/-- A `SmoothExactPenaltyMethodRunFor problem` is a source-facing Section 12.7 run of
Algorithm 12.7.1 for the fixed equality-constrained problem `(12.7.4)`-`(12.7.5)`: besides the
basic problem-compatibility bridge `IsSmoothExactPenaltyMethodFor`, it records the source Step-3
semantics that on every live nonterminated stage the genuine inner-loop penalty parameters
`σ_(k,i)` agree with the carried stage parameter `σ_(k,-1) = sigmaStart k` for all source
indices `i ≤ acceptedInnerIndex k`, and that those live source penalty parameters are positive.
The special start-of-stage identity `sigma k 0 = sigmaStart k` is retained as a named companion
field. This keeps Lemma 12.7.2 on the actual source Step-3 penalty sequence rather than on
arbitrary admissible totalized bookkeeping. -/
structure SmoothExactPenaltyMethodRunFor
    (problem : EqualityConstrainedProblem n m)
    extends SmoothExactPenaltyMethod n m where
  isFor : IsSmoothExactPenaltyMethodFor problem toSmoothExactPenaltyMethod
  sigma_eq_sigmaStart_of_live :
    ∀ k : ℕ, 1 ≤ k → ¬ toSmoothExactPenaltyMethod.terminatedAt k → ∀ i : ℕ,
      i ≤ acceptedInnerIndex k → sigma k i = sigmaStart k
  sigma_pos_of_live :
    ∀ k : ℕ, 1 ≤ k → ¬ toSmoothExactPenaltyMethod.terminatedAt k → ∀ i : ℕ,
      i ≤ acceptedInnerIndex k → 0 < sigma k i
  sigma_zero_eq_sigmaStart :
    ∀ k : ℕ, 1 ≤ k → ¬ toSmoothExactPenaltyMethod.terminatedAt k → sigma k 0 = sigmaStart k

/-- `sourcePenaltyParameter method k i` is the source-facing Step-3 penalty parameter
`σ_(k,i)`: while no earlier stage below `k` satisfies the Step-2 stopping test it keeps the
stage-`k` data, so at the first terminating stage it preserves the carried start value
`σ_(k,0) = σ_(k,-1)` rather than jumping immediately to a frozen tail. Once some earlier stage
has already terminated, it freezes at the carried stage-start penalty parameter of the first
terminated stage. This avoids reading arbitrary post-termination bookkeeping as genuine Step-3
data. -/
noncomputable def sourcePenaltyParameter
    (method : SmoothExactPenaltyMethod n m) (k i : ℕ) : ℝ := by
  classical
  exact
    if h : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j then
      method.sigmaStart (Nat.find h)
    else if method.terminatedAt k then
      method.sigmaStart k
    else
      method.sigma k i

/-- If no stage up to `k` satisfies the Step-2 stopping test, then the source-facing Step-3
penalty parameter agrees with the recorded inner-loop value `method.sigma k i`. -/
theorem sourcePenaltyParameter_eq_sigma_of_no_terminatedAt
    (method : SmoothExactPenaltyMethod n m) {k i : ℕ}
    (hk : 1 ≤ k)
    (hNoTerminated : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j) :
    sourcePenaltyParameter method k i = method.sigma k i := by
  have hNoPast : ¬ ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j := by
    intro hPast
    rcases hPast with ⟨j, hj1, hjk, hjTerm⟩
    exact hNoTerminated ⟨j, hj1, Nat.le_of_lt hjk, hjTerm⟩
  have hkNotTerminated : ¬ method.terminatedAt k := by
    intro hkTerminated
    exact hNoTerminated ⟨k, hk, le_rfl, hkTerminated⟩
  simp [sourcePenaltyParameter, hNoPast, hkNotTerminated]

/-- `IsSourcePenaltyParameterIndex method k i` means that `i` is a genuine source index for the
stage-`k` Step-3 penalty parameter `σ_(k,i)`: if some earlier stage has already terminated, the
frozen source-facing tail no longer depends on `i`, so every index is admissible; if `k` is the
first terminating stage, only the carried start value `σ_(k,0)` is genuine; otherwise `k`
belongs to the live inner-loop run and the source-facing penalty parameter is the accepted
Step-3 value `σ_(k,acceptedInnerIndex k)`, so the only genuine live source index is
`i = acceptedInnerIndex k`. -/
def IsSourcePenaltyParameterIndex
    (method : SmoothExactPenaltyMethod n m) (k i : ℕ) : Prop := by
  classical
  exact
    if ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j then
      True
    else if method.terminatedAt k then
      i = 0
    else
      i = method.acceptedInnerIndex k

/-- `PenaltyParameterStabilizesAt method k'` records that from stage `k'` onward every
source-facing accepted/carry-over Step-3 penalty parameter of `method` agrees with the positive
stage-`0` source-facing penalty parameter at stage `k'`. This is the source conclusion
`σ_(k,i) = σ_(k',0) = σbar > 0` from `(12.7.10)`, interpreted on the actual accepted Step-3
penalty sequence and the frozen post-termination tail, rather than on arbitrary rejected-trial
bookkeeping indices. -/
structure PenaltyParameterStabilizesAt
    (method : SmoothExactPenaltyMethod n m) (k' : ℕ) : Prop where
  sigmaZero_pos : 0 < sourcePenaltyParameter method k' 0
  eventually_eq :
    ∀ k : ℕ, k' ≤ k → ∀ i : ℕ,
      IsSourcePenaltyParameterIndex method k i →
      sourcePenaltyParameter method k i = sourcePenaltyParameter method k' 0

end Chapter12Lemma1272Bridge
