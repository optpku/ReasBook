/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_3_1
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.SufficientDecrease

noncomputable section

section Chapter11Theorem1132SufficientDecrease

variable {basicDim nonbasicDim : ℕ}

#check @_root_.generalizedReducedGradientSufficientDecreaseAccepts

#check @_root_.generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease

/-- A generalized reduced-gradient run equipped with the Step 6 backtracking and Step 7
sufficient-decrease search data used in Theorem 11.3.2. This owner replaces the original
strict-decrease Step 7 test of Algorithm 11.3.1 by the modified search rule `(11.3.5)`,
while retaining the Step 3 positivity of the initial steplengths `α_k⁽⁰⁾` on continuing
stages and the source equality-feasibility invariant `c(xₖ) = 0` along active iterates. -/
structure GeneralizedReducedGradientSufficientDecreaseMethod
    (β : ℝ) extends @_root_.GeneralizedReducedGradientRun basicDim nonbasicDim where
  εBar : ℝ
  maxCorrections : ℕ
  acceptedBacktrack : ℕ → ℕ
  acceptedCorrection : ℕ → ℕ
  epsilonBar_pos : 0 < εBar
  maxCorrections_pos : 0 < maxCorrections
  initialStepSize_pos :
    ∀ k, 1 ≤ k → active (k + 1) → 0 < initialStepSize k
  constraint_iterate_eq_zero_of_active :
    ∀ k, 1 ≤ k → active k → constraint (iterate k) = 0
  earlierBacktrackingRejected :
    ∀ k, 1 ≤ k → active (k + 1) →
      ∀ l, l < acceptedBacktrack k →
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            objective
            constraint
            basicJacobian
            reducedGradient
            initialStepSize
            β
            εBar
            maxCorrections
            iterate
            k
            l =
          none
  acceptedCorrectionAt_eq_some :
    ∀ k, 1 ≤ k → active (k + 1) →
      generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
          objective
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          β
          εBar
          maxCorrections
          iterate
          k
          (acceptedBacktrack k) =
        some (acceptedCorrection k)
  iterate_succ_eq_acceptedTrialPoint :
    ∀ k, 1 ≤ k → active (k + 1) →
      iterate (k + 1) =
        generalizedReducedGradientStageTrialPoint
          constraint
          basicJacobian
          reducedGradient
          initialStepSize
          iterate
          k
          (acceptedBacktrack k)
          (acceptedCorrection k)

variable {β : ℝ}

/-- Forget the Step 6 backtracking counters and retain only the underlying generalized
reduced-gradient run. -/
abbrev GeneralizedReducedGradientSufficientDecreaseMethod.toRun
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β) :
    @_root_.GeneralizedReducedGradientRun basicDim nonbasicDim :=
  method.toGeneralizedReducedGradientRun

/-- The accepted Step 6 steplength at a continuing stage is the initial steplength `α_k⁽⁰⁾`
after the recorded number of halvings. -/
def GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k : ℕ) : ℝ :=
  generalizedReducedGradientTrialStepSize
    (method.initialStepSize k)
    (method.acceptedBacktrack k)

/-- The accepted Step 4/Step 5 trial point at a continuing stage is the point determined by the
accepted Step 6 backtracking count and the accepted correction count returned by the modified
Step 7 sufficient-decrease search. -/
def GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialPoint
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k : ℕ) : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  generalizedReducedGradientStageTrialPoint
    method.constraint
    method.basicJacobian
    method.reducedGradient
    method.initialStepSize
    method.iterate
    k
    (method.acceptedBacktrack k)
    (method.acceptedCorrection k)

/-- Helper for Chapter11 Theorem 11.3.2:
`method.hasUniformFirstCorrectionTailControl` is the canonical owner-level bridge for the
bounded-tail / compactness / multiplier-control input that the current formalization needs
beyond the source-visible `C²` and Step 2 / Step 3 hypotheses. It asks for one compact tube
containing every explicit first-correction segment together with a uniform bound on the Step 2
multipliers along continuing stages. -/
def GeneralizedReducedGradientSufficientDecreaseMethod.hasUniformFirstCorrectionTailControl
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β) :
    Prop :=
  ∃ tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)),
    IsCompact tube ∧
      ∃ M ∈ Set.Ioi (0 : ℝ),
        (∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
          method.iterate k + t •
              (generalizedReducedGradientStageTrialPoint
                  method.constraint
                  method.basicJacobian
                  method.reducedGradient
                  method.initialStepSize
                  method.iterate
                  k
                  l
                  1 -
                method.iterate k) ∈
            tube) ∧
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖method.multiplier k‖ ≤ M

/-- Helper for Chapter11 Theorem 11.3.2:
`method.hasUniformFirstCorrectionEstimates` records the theorem-local first-correction
Taylor-control constants derived from the owner-side tail-control bridge
`method.hasUniformFirstCorrectionTailControl`. This is internal analytic proof data rather than
the final source-facing theorem hypothesis. -/
def GeneralizedReducedGradientSufficientDecreaseMethod.hasUniformFirstCorrectionEstimates
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β) :
    Prop :=
  ∃ KConstraint ∈ Set.Ioi (0 : ℝ),
    ∃ KObjective ∈ Set.Ioi (0 : ℝ),
      (∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint
            (generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1)‖ ≤
          KConstraint *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) ^ 2) ∧
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        method.objective
            (generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1) ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : Nat) +
            KObjective *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖) ^ 2

end Chapter11Theorem1132SufficientDecrease
