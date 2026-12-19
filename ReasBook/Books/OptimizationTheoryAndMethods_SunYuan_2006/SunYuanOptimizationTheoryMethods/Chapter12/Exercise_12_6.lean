/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Algorithm_12_5_1
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.EqualityConstrainedProblem
import SunYuanOptimizationTheoryMethods.Chapter12.Remark_12_4_extra_1

noncomputable section

-- Semantic recall:
-- * `Algorithm_12_5_1` already owns the source-facing watchdog API for Algorithm 12.5.1.
-- * Definition 12.5-extra-1 already owns the Chapter 12 watchdog merit/model and sufficient-
--   reduction API under `StandardPenaltyProblem`.
-- * `EqualityConstrainedProblem` already owns the canonical equality-only bridge
--   `EqualityConstrainedProblem.toStandardPenaltyProblem`.
-- * `Remark_12_4_extra_1` already owns the concrete Maratos example data
--   `maratosObjective`, `maratosConstraint`, `maratosPath`, `maratosStep`,
--   `maratosTrialPoint`, `maratosProblem`, and the Maratos exact-penalty increase theorem.
-- * This file therefore keeps only the exercise-specific watchdog specialization and a thin
--   bridge from the watchdog merit owner to the chapter-level Maratos exact-penalty owner
--   through `maratosProblem.toStandardPenaltyProblem`.

section

local notation "Point" => EuclideanSpace ℝ (Fin 2)
local notation "PenaltyWeights" => EuclideanSpace ℝ (Fin 1)
local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℝ

open scoped StandardPenaltyProblem

/-- The single watchdog penalty weight for the Maratos equality constraint is the scalar `σ`. -/
def maratosPenaltyWeights (σ : ℝ) : PenaltyWeights :=
  EuclideanSpace.single 0 σ

local notation:max "P_" σ =>
  P_[maratosProblem.toStandardPenaltyProblem] (maratosPenaltyWeights σ)

/-- For the Maratos example, the Chapter 12 watchdog merit function for the equality-only bridge
`maratosProblem.toStandardPenaltyProblem` agrees with the chapter's canonical `L₁` exact-penalty
function with parameter `σ`. -/
theorem maratosWatchdogMeritFunction_eq_l1ExactPenalty
    (σ : ℝ) (x : Point) :
    (P_ σ) x =
      maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ x := by
  rw [StandardPenaltyProblem.watchdogMeritFunction_apply, maratosL1ExactPenalty_eq]
  simp [maratosProblem, maratosPenaltyWeights, EqualityConstrainedProblem.toStandardPenaltyProblem,
    StandardPenaltyProblem.watchdogPenaltyTerm, StandardPenaltyProblem.constraintViolation]

#print axioms maratosPenaltyWeights

local notation:max "SR_[" σ ", " β ", " iterate ", " hessianApprox "]" =>
  StandardPenaltyProblem.IsWatchdogSufficientReduction
    maratosProblem.toStandardPenaltyProblem
    (maratosPenaltyWeights σ)
    β
    iterate
    hessianApprox
    1
    1

/-- `maratosWatchdogRunAt σ β ε method hessianApprox` records the stage-`1` Maratos data for a
Chapter 12 watchdog method and requires its relaxed Step-3 test to be exactly the specialized
watchdog sufficient-reduction condition `SR_[σ, β, method.iterate, hessianApprox]` for the
canonical merit function `P_ σ`. -/
def maratosWatchdogRunAt
    (σ β ε : ℝ)
    (method : WatchdogMethod 2)
    (hessianApprox : ℕ → Matrix2) : Prop :=
  method.penaltyFunction = (P_ σ) ∧
    method.iterate 1 = maratosPath ε ∧
    method.direction 1 = maratosStep ε ∧
    method.stepSize 1 = 1 ∧
    method.trialPointAt 1 = maratosTrialPoint ε ∧
    (method.relaxedCriterion 1 ↔ SR_[σ, β, method.iterate, hessianApprox])

/-- Unfolding `maratosWatchdogRunAt σ β ε method hessianApprox` gives the concrete Maratos
stage-`1` watchdog data together with the specialized Step-3 sufficient-reduction test. -/
theorem maratosWatchdogRunAt_iff
    (σ β ε : ℝ)
    (method : WatchdogMethod 2)
    (hessianApprox : ℕ → Matrix2) :
    maratosWatchdogRunAt σ β ε method hessianApprox ↔
      method.penaltyFunction = (P_ σ) ∧
        method.iterate 1 = maratosPath ε ∧
        method.direction 1 = maratosStep ε ∧
        method.stepSize 1 = 1 ∧
        method.trialPointAt 1 = maratosTrialPoint ε ∧
        (method.relaxedCriterion 1 ↔ SR_[σ, β, method.iterate, hessianApprox]) :=
  Iff.rfl

/-- A Maratos watchdog run records the concrete stage-`1` trial point as `maratosTrialPoint ε`.
-/
theorem maratosWatchdogRunAt_trialPointAt_one_eq
    {σ β ε : ℝ}
    {method : WatchdogMethod 2}
    {hessianApprox : ℕ → Matrix2}
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox) :
    method.trialPointAt 1 = maratosTrialPoint ε :=
  hRun.2.2.2.2.1

/-- A Maratos watchdog run identifies the Step-3 relaxed test with the specialized watchdog
sufficient-reduction condition at stage `1`. -/
theorem maratosWatchdogRunAt_relaxedCriterion_iff
    (σ β ε : ℝ)
    (method : WatchdogMethod 2)
    (hessianApprox : ℕ → Matrix2)
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox) :
    method.relaxedCriterion 1 ↔ SR_[σ, β, method.iterate, hessianApprox] :=
  hRun.2.2.2.2.2

/-- Under a Maratos watchdog run, the specialized sufficient-reduction condition implies the
relaxed Step-3 criterion at stage `1`. -/
theorem maratosWatchdogRunAt_relaxedCriterion
    {σ β ε : ℝ}
    {method : WatchdogMethod 2}
    {hessianApprox : ℕ → Matrix2}
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox)
    (hSufficient : SR_[σ, β, method.iterate, hessianApprox]) :
    method.relaxedCriterion 1 :=
  (maratosWatchdogRunAt_relaxedCriterion_iff σ β ε method hessianApprox hRun).2 hSufficient

/-- Under a Maratos watchdog run, the relaxed Step-3 criterion at stage `1` is equivalent to
the specialized sufficient-reduction condition. -/
theorem maratosWatchdogRunAt_sufficientReduction
    {σ β ε : ℝ}
    {method : WatchdogMethod 2}
    {hessianApprox : ℕ → Matrix2}
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox)
    (hRelaxed : method.relaxedCriterion 1) :
    SR_[σ, β, method.iterate, hessianApprox] :=
  (maratosWatchdogRunAt_relaxedCriterion_iff σ β ε method hessianApprox hRun).1 hRelaxed

/-- `WatchdogOvercomesMaratosEffectAt σ ε method` packages the three stage-`2` conclusions
used in Exercise 12.6: the watchdog switches to relaxed mode, keeps the Maratos trial point
as the next iterate, and the usual `L₁` exact penalty function still increases there. -/
def WatchdogOvercomesMaratosEffectAt
    (σ ε : ℝ)
    (method : WatchdogMethod 2) : Prop :=
  method.lineSearchType 2 = WatchdogLineSearchType.relaxed ∧
    method.iterate 2 = maratosTrialPoint ε ∧
      maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosTrialPoint ε) >
        maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosPath ε)

/-- Unfolding `WatchdogOvercomesMaratosEffectAt σ ε method` gives the three source-facing stage-`2`
Maratos conclusions. -/
theorem watchdogOvercomesMaratosEffectAt_iff
    (σ ε : ℝ)
    (method : WatchdogMethod 2) :
    WatchdogOvercomesMaratosEffectAt σ ε method ↔
      method.lineSearchType 2 = WatchdogLineSearchType.relaxed ∧
        method.iterate 2 = maratosTrialPoint ε ∧
          maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosTrialPoint ε) >
            maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosPath ε) :=
  Iff.rfl

/-- Helper for Chapter12 Exercise 12.6: the Maratos watchdog merit strictly increases from
`maratosPath ε` to the full-step trial point. -/
theorem maratosWatchdogPenalty_strictIncrease
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    (P_ σ) (maratosTrialPoint ε) > (P_ σ) (maratosPath ε) := by
  -- Rewrite the watchdog merit to the canonical exact-penalty owner and reuse the chapter result.
  rw [maratosWatchdogMeritFunction_eq_l1ExactPenalty,
    maratosWatchdogMeritFunction_eq_l1ExactPenalty]
  exact maratosExample_l1Penalty_increases hσ hε

/-- Helper for Chapter12 Exercise 12.6: during a Maratos watchdog run, the Step-4 penalty test
fails at stage `1`, so the candidate watchdog index stays equal to the current watchdog index. -/
theorem maratosWatchdogRunAt_candidateIndex_eq_watchdogIndex
    {σ β ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    {method : WatchdogMethod 2}
    {hessianApprox : ℕ → Matrix2}
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox) :
    method.candidateWatchdogIndex 1 = method.watchdogIndex 1 := by
  -- Reduce the Step-4 update to the Maratos penalty comparison at the recorded stage-`1` data.
  apply WatchdogMethod.candidateWatchdogIndex_eq_watchdogIndex_of_not_penalty_le method 1 le_rfl
  intro hPenalty
  have hPenalty' : (P_ σ) (maratosTrialPoint ε) ≤ (P_ σ) (maratosPath ε) := by
    rw [hRun.1, maratosWatchdogRunAt_trialPointAt_one_eq hRun,
      WatchdogMethod.storedIterateAt_eq, method.watchdogIndex_one, hRun.2.1] at hPenalty
    simpa using hPenalty
  exact (not_le_of_gt (maratosWatchdogPenalty_strictIncrease hσ hε)) hPenalty'

/-- Helper for Chapter12 Exercise 12.6: at the boundary case `l = k = 1`, the first iterate is
automatically the best watchdog point once `iterate 1 = maratosPath ε` is fixed. -/
theorem maratosBestPointIndexAtOne
    {σ ε : ℝ}
    {iterate : ℕ → Point}
    (hIterateOne : iterate 1 = maratosPath ε) :
    StandardPenaltyProblem.IsWatchdogBestPointIndex
      maratosProblem.toStandardPenaltyProblem
      (maratosPenaltyWeights σ)
      iterate
      1
      1 := by
  -- Only the single index `i = 1` is admissible when `k = 1`.
  rw [StandardPenaltyProblem.isWatchdogBestPointIndex_iff]
  refine ⟨le_rfl, le_rfl, ?_⟩
  intro i hi1 hi2
  have hi : i = 1 := le_antisymm hi2 hi1
  subst hi
  simp [hIterateOne]

/-- Helper for Chapter12 Exercise 12.6: the witness stage-`1` Hessian acts only on the second
coordinate and is scaled so that the stage-`1` watchdog model matches the sufficient-reduction
threshold exactly. -/
def maratosWitnessHessianMatrix (σ β : ℝ) : Matrix2 :=
  fun i j ↦ if i = 1 ∧ j = 1 then 4 + 2 * (1 + σ) / β else 0

/-- Helper for Chapter12 Exercise 12.6: with the witness Hessian, the stage-`1` watchdog model
at `maratosTrialPoint ε` is the explicit scalar value needed for the sufficient-reduction test.
-/
theorem maratosWitnessModelValueAtTrial
    {σ β ε : ℝ} (hβ : 0 < β) :
    (P_[maratosProblem.toStandardPenaltyProblem] (maratosPenaltyWeights σ)^(
        maratosPath ε,
        maratosWitnessHessianMatrix σ β)) (maratosTrialPoint ε) =
      (1 + (1 + σ) / β) * ε ^ (2 : ℕ) := by
  -- Expand the model directly so the proof stays independent of upstream placeholder theorems.
  have hObjective :
      maratosObjective
          (EuclideanSpace.single 0 (ε ^ (2 : ℕ)) + EuclideanSpace.single 1 ε) =
        ε ^ (2 : ℕ) := by
    simpa [maratosPath] using maratosExample_objective_atPath ε
  have hObjectiveGradient :
      gradient maratosObjective
          (EuclideanSpace.single 0 (ε ^ (2 : ℕ)) + EuclideanSpace.single 1 ε) =
        EuclideanSpace.single 0 (-2 : ℝ) + EuclideanSpace.single 1 (6 * ε) := by
    simpa [maratosPath] using maratosObjectiveGradient_atPath ε
  have hConstraintGradient :
      gradient maratosConstraint
          (EuclideanSpace.single 0 (ε ^ (2 : ℕ)) + EuclideanSpace.single 1 ε) =
        EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (-2 * ε) := by
    simpa [maratosPath] using maratosConstraintGradient_atPath ε
  simp [StandardPenaltyProblem.watchdogMeritModel,
    StandardPenaltyProblem.watchdogModeledPenaltyTerm,
    StandardPenaltyProblem.watchdogLinearizedConstraintValue,
    maratosPenaltyWeights, maratosWitnessHessianMatrix,
    EqualityConstrainedProblem.toStandardPenaltyProblem,
    StandardPenaltyProblem.objective, StandardPenaltyProblem.constraint,
    maratosProblem, maratosConstraint, maratosPath, maratosTrialPoint, maratosStep,
    dotProduct, Fin.sum_univ_two, Matrix.mulVec,
    hObjective, hObjectiveGradient, hConstraintGradient]
  field_simp [ne_of_gt hβ]
  simp
  ring_nf

/-- Helper for Chapter12 Exercise 12.6: once the first two witness iterates are fixed to the
Maratos path and trial point and the stage-`1` Hessian is the witness matrix, the specialized
watchdog sufficient-reduction condition holds at `(l, k) = (1, 1)`. -/
theorem maratosWitnessSufficientReduction
    {σ β ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ)))
    {iterate : ℕ → Point}
    {hessianApprox : ℕ → Matrix2}
    (hIterateOne : iterate 1 = maratosPath ε)
    (hIterateTwo : iterate 2 = maratosTrialPoint ε)
    (hHessianOne : hessianApprox 1 = maratosWitnessHessianMatrix σ β) :
    SR_[σ, β, iterate, hessianApprox] := by
  -- Package the sufficient-reduction class from the explicit best index and inequality.
  rw [StandardPenaltyProblem.isWatchdogSufficientReduction_iff]
  refine ⟨hβ, maratosBestPointIndexAtOne (σ := σ) (ε := ε) hIterateOne, ?_⟩
  -- Normalize the inequality to scalar identities on the Maratos path, trial point, and model.
  rw [hIterateOne, hIterateTwo, hHessianOne,
    maratosWatchdogMeritFunction_eq_l1ExactPenalty,
    maratosWatchdogMeritFunction_eq_l1ExactPenalty, maratosL1ExactPenalty_eq,
    maratosL1ExactPenalty_eq,
    maratosExample_objective_atTrialPoint, maratosExample_objective_atPath,
    maratosExample_constraint_atTrialPoint, maratosExample_constraint_atPath,
    maratosWitnessModelValueAtTrial (σ := σ) (β := β) (ε := ε) hβ.1]
  rw [abs_neg, abs_of_nonneg (pow_two_nonneg ε), abs_zero]
  have hβ0 : β ≠ 0 := ne_of_gt hβ.1
  field_simp [hβ0]
  nlinarith

/-- If the stage-`1` Maratos data are recorded and the specialized sufficient-reduction test
holds, then the algorithm-level watchdog update yields the stage-`2` Maratos conclusion of
Exercise 12.6. This is the bridge from the canonical Chapter 12 watchdog API to the
source-facing statement. -/
theorem maratosWatchdogRunAt_watchdogOvercomesMaratosEffectAt
    {σ β ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    {method : WatchdogMethod 2}
    {hessianApprox : ℕ → Matrix2}
    (hRun : maratosWatchdogRunAt σ β ε method hessianApprox)
    (hSufficient : SR_[σ, β, method.iterate, hessianApprox]) :
    WatchdogOvercomesMaratosEffectAt σ ε method := by
  -- Route correction: use the algorithm-owner Step-3/Step-4/Step-5 update lemmas directly at
  -- `k = 1` instead of unfolding the method record.
  rw [watchdogOvercomesMaratosEffectAt_iff]
  refine ⟨?_, ?_, maratosExample_l1Penalty_increases hσ hε⟩
  · have hRelaxed : method.relaxedCriterion 1 :=
      maratosWatchdogRunAt_relaxedCriterion hRun hSufficient
    -- Step 3 switches the next line-search type to `relaxed`.
    exact WatchdogMethod.lineSearchType_succ_eq_relaxed method 1 le_rfl hRelaxed
  · -- Step 4 keeps the current watchdog index because the penalty increases at the trial point.
    have hCandidate :
        method.candidateWatchdogIndex 1 = method.watchdogIndex 1 :=
      maratosWatchdogRunAt_candidateIndex_eq_watchdogIndex hσ hε hRun
    have hWindow :
        1 < method.candidateWatchdogIndex 1 + method.watchdogWindow := by
      rw [hCandidate, method.watchdogIndex_one]
      simpa using Nat.add_lt_add_left method.watchdogWindow_pos 1
    -- Step 5 therefore keeps the trial point as the next iterate.
    rw [WatchdogMethod.iterate_succ_eq_trialPointAt_of_lt_watchdogWindow method 1 le_rfl hWindow,
      maratosWatchdogRunAt_trialPointAt_one_eq hRun]

/-- Chapter12 Exercise 12.6: for every positive penalty parameter `σ` and every
`β ∈ (0, 1 / 2)`, there is a threshold `δ > 0` such that whenever `0 < ε < δ`, one can choose
a Chapter 12 watchdog method `method` and a stage-`1` model sequence `hessianApprox` whose
Maratos data satisfy `x₁ = maratosPath ε`, `d₁ = maratosStep ε`, `α₁ = 1`, and
`x₁ + α₁ d₁ = maratosTrialPoint ε`, for which the specialized Step-3 sufficient-reduction
condition `SR_[σ, β, method.iterate, hessianApprox]` holds, and which therefore switches to
relaxed mode at stage `2` and keeps `maratosTrialPoint ε` as the next iterate even though the
usual `L₁` exact penalty function increases there. In this sense the watchdog technique can
overcome the Maratos effect. -/
theorem watchdogTechnique_overcomesMaratosEffect
    {σ β : ℝ} (hσ : 0 < σ) (hβ : β ∈ Set.Ioo (0 : ℝ) ((1 / 2 : ℝ))) :
    ∃ δ > 0, ∀ {ε : ℝ} (_hε : 0 < ε) (_hεδ : ε < δ),
      ∃ (method : WatchdogMethod 2) (hessianApprox : ℕ → Matrix2),
        maratosWatchdogRunAt σ β ε method hessianApprox ∧
          SR_[σ, β, method.iterate, hessianApprox] ∧
          WatchdogOvercomesMaratosEffectAt σ ε method := by
  -- The witness watchdog method works for every `ε > 0`, so we can fix `δ = 1`.
  refine ⟨1, zero_lt_one, ?_⟩
  intro ε hε hεδ
  let iterate : ℕ → Point := fun
    | 0 => maratosPath ε
    | 1 => maratosPath ε
    | 2 => maratosTrialPoint ε
    | _ + 3 => maratosPath ε
  let trialIterate : ℕ → Point := fun
    | 0 => maratosPath ε
    | 1 => maratosTrialPoint ε
    | _ + 2 => maratosPath ε
  let direction : ℕ → Point := fun
    | 0 => 0
    | 1 => maratosStep ε
    | 2 => maratosPath ε - maratosTrialPoint ε
    | _ + 3 => 0
  let stepSize : ℕ → ℝ := fun _ ↦ 1
  let hessianApprox : ℕ → Matrix2 := fun
    | 1 => maratosWitnessHessianMatrix σ β
    | _ => 0
  let sufficient : Prop := SR_[σ, β, iterate, hessianApprox]
  let relaxedCriterion : ℕ → Prop := fun
    | 1 => sufficient
    | _ => False
  let lineSearchType : ℕ → WatchdogLineSearchType := fun
    | 0 => WatchdogLineSearchType.standard
    | 1 => WatchdogLineSearchType.standard
    | 2 => watchdogNextLineSearchType sufficient
    | _ + 3 => WatchdogLineSearchType.standard
  let watchdogIndex : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | k + 3 => k + 3
  let candidateWatchdogIndex : ℕ → ℕ := fun
    | 0 => 1
    | 1 => 1
    | k + 2 => k + 3
  have hWatchdogWindowPos : 0 < (1 : ℕ) := by decide
  have hIterateOne : iterate 1 = maratosPath ε := by
    simp [iterate]
  have hIterateTwo : iterate 2 = maratosTrialPoint ε := by
    simp [iterate]
  have hDirectionOne : direction 1 = maratosStep ε := by
    simp [direction]
  have hStepSizeOne : stepSize 1 = 1 := by
    simp [stepSize]
  have hLineSearchTypeOne : lineSearchType 1 = WatchdogLineSearchType.standard := by
    simp [lineSearchType]
  have hWatchdogIndexOne : watchdogIndex 1 = 1 := by
    simp [watchdogIndex]
  have hHessianOne : hessianApprox 1 = maratosWitnessHessianMatrix σ β := by
    simp [hessianApprox]
  have hStepSizePos : ∀ k : ℕ, 1 ≤ k → 0 < stepSize k := by
    intro k hk
    simp [stepSize]
  have hLineSearchSpec :
      ∀ k : ℕ, 1 ≤ k →
        (fun _ _ _ _ ↦ True) (lineSearchType k) (iterate k) (direction k) (stepSize k) := by
    intro k hk
    simp
  have hTrialIterateEq :
      ∀ k : ℕ, 1 ≤ k →
        trialIterate k = watchdogTrialPoint (iterate k) (direction k) (stepSize k) := by
    intro k hk
    cases k with
    | zero => cases hk
    | succ k =>
        cases k with
        | zero =>
            simp [trialIterate, iterate, direction, stepSize, watchdogTrialPoint,
              maratosTrialPoint]
        | succ k =>
            cases k with
            | zero =>
                simp [trialIterate, iterate, direction, stepSize, watchdogTrialPoint,
                  sub_eq_add_neg, add_left_comm, add_comm]
            | succ k =>
                simp [trialIterate, iterate, direction, stepSize, watchdogTrialPoint]
  have hLineSearchTypeSuccRelaxed :
      ∀ k : ℕ, 1 ≤ k → relaxedCriterion k →
        lineSearchType (k + 1) = WatchdogLineSearchType.relaxed := by
    intro k hk hRelaxed
    cases k with
    | zero => cases hk
    | succ k =>
        cases k with
        | zero =>
            simpa [lineSearchType, relaxedCriterion, sufficient] using
              watchdogNextLineSearchType_eq_relaxed hRelaxed
        | succ k =>
            cases hRelaxed
  have hLineSearchTypeSuccStandard :
      ∀ k : ℕ, 1 ≤ k → ¬ relaxedCriterion k →
        lineSearchType (k + 1) = WatchdogLineSearchType.standard := by
    intro k hk hStandard
    cases k with
    | zero => cases hk
    | succ k =>
        cases k with
        | zero =>
            have hSufficientFalse : ¬ sufficient := by
              simpa [relaxedCriterion, sufficient] using hStandard
            simpa [lineSearchType, sufficient] using
              watchdogNextLineSearchType_eq_standard hSufficientFalse
        | succ k =>
            simp [lineSearchType]
  have hCandidateWatchdogIndexEq :
      ∀ k : ℕ, 1 ≤ k →
        candidateWatchdogIndex k =
          watchdogCandidateIndex (P_ σ) iterate (watchdogIndex k) k (trialIterate k) := by
    intro k hk
    cases k with
    | zero => cases hk
    | succ k =>
        cases k with
        | zero =>
            rw [watchdogCandidateIndex_eq]
            simp [candidateWatchdogIndex, iterate, trialIterate, watchdogIndex]
            simpa [StandardPenaltyProblem.watchdogMeritFunction_apply] using
              maratosWatchdogPenalty_strictIncrease hσ hε
        | succ k =>
            cases k with
            | zero =>
                simp [candidateWatchdogIndex, iterate, trialIterate, watchdogIndex,
                  watchdogCandidateIndex_eq]
            | succ k =>
                simp [candidateWatchdogIndex, iterate, trialIterate, watchdogIndex,
                  watchdogCandidateIndex_eq]
  have hIterateSuccEq :
      ∀ k : ℕ, 1 ≤ k →
        iterate (k + 1) =
          watchdogNextIterate iterate (trialIterate k) (candidateWatchdogIndex k) 1 k := by
    intro k hk
    cases k with
    | zero => cases hk
    | succ k =>
        cases k with
        | zero =>
            have hWindow : 1 < candidateWatchdogIndex 1 + 1 := by
              simp [candidateWatchdogIndex]
            simp [iterate, trialIterate, candidateWatchdogIndex, watchdogNextIterate_eq, hWindow]
        | succ k =>
            cases k with
            | zero =>
                have hWindow : 2 < candidateWatchdogIndex 2 + 1 := by
                  simp [candidateWatchdogIndex]
                simp [iterate, trialIterate, candidateWatchdogIndex, watchdogNextIterate_eq,
                  hWindow]
            | succ k =>
                have hWindow : k + 3 < candidateWatchdogIndex (k + 3) + 1 := by
                  simp [candidateWatchdogIndex]
                simp [iterate, trialIterate, candidateWatchdogIndex, watchdogNextIterate_eq,
                  hWindow]
  have hWatchdogIndexSuccEq :
      ∀ k : ℕ, 1 ≤ k →
        watchdogIndex (k + 1) = watchdogNextIndex (candidateWatchdogIndex k) 1 k := by
    intro k hk
    cases k with
    | zero => cases hk
    | succ k =>
        cases k with
        | zero =>
            have hWindow : 1 < candidateWatchdogIndex 1 + 1 := by
              simp [candidateWatchdogIndex]
            simp [watchdogIndex, candidateWatchdogIndex, watchdogNextIndex_eq, hWindow]
        | succ k =>
            cases k with
            | zero =>
                have hWindow : 2 < candidateWatchdogIndex 2 + 1 := by
                  simp [candidateWatchdogIndex]
                simp [watchdogIndex, candidateWatchdogIndex, watchdogNextIndex_eq, hWindow]
            | succ k =>
                have hWindow : k + 3 < candidateWatchdogIndex (k + 3) + 1 := by
                  simp [candidateWatchdogIndex]
                simp [watchdogIndex, candidateWatchdogIndex, watchdogNextIndex_eq, hWindow]
  have hSufficient : SR_[σ, β, iterate, hessianApprox] :=
    maratosWitnessSufficientReduction hβ hIterateOne hIterateTwo hHessianOne
  let method : WatchdogMethod 2 := {
    penaltyFunction := (P_ σ)
    lineSearch := fun _ _ _ _ ↦ True
    relaxedCriterion := relaxedCriterion
    terminationCriterion := fun _ ↦ False
    watchdogWindow := 1
    initialPoint := maratosPath ε
    iterate := iterate
    trialIterate := trialIterate
    direction := direction
    stepSize := stepSize
    lineSearchType := lineSearchType
    watchdogIndex := watchdogIndex
    candidateWatchdogIndex := candidateWatchdogIndex
    watchdogWindow_pos := hWatchdogWindowPos
    iterate_one := hIterateOne
    lineSearchType_one := hLineSearchTypeOne
    watchdogIndex_one := hWatchdogIndexOne
    stepSize_pos := hStepSizePos
    lineSearch_spec := hLineSearchSpec
    trialIterate_eq := hTrialIterateEq
    lineSearchType_succ_relaxed := hLineSearchTypeSuccRelaxed
    lineSearchType_succ_standard := hLineSearchTypeSuccStandard
    candidateWatchdogIndex_eq := hCandidateWatchdogIndexEq
    iterate_succ_eq := hIterateSuccEq
    watchdogIndex_succ_eq := hWatchdogIndexSuccEq
  }
  have hRun : maratosWatchdogRunAt σ β ε method hessianApprox := by
    -- The witness method records exactly the Maratos stage-`1` data by construction.
    rw [maratosWatchdogRunAt_iff]
    refine ⟨rfl, hIterateOne, hDirectionOne, hStepSizeOne, ?_, ?_⟩
    · simp [method, WatchdogMethod.trialPointAt, trialIterate]
    · simp [method, relaxedCriterion, sufficient]
  have hMethodSufficient : SR_[σ, β, method.iterate, hessianApprox] := by
    simpa [method] using hSufficient
  refine ⟨method, hessianApprox, hRun, ?_, ?_⟩
  · exact hMethodSufficient
  · exact maratosWatchdogRunAt_watchdogOvercomesMaratosEffectAt hσ hε hRun hMethodSufficient

end
