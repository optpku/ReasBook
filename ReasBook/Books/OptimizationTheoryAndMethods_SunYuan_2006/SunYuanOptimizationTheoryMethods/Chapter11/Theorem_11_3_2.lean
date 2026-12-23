/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_24
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_3_1
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_3_2.SufficientDecrease

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

section Chapter11Theorem1132

variable {basicDim nonbasicDim : ℕ}
variable {β : ℝ}

/-- The explicit stage-uniform small-step acceptance side condition used in the formalization of
Chapter11 Theorem 11.3.2. -/
private def GeneralizedReducedGradientSufficientDecreaseMethod.HasUniformAcceptanceThreshold
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β) :
    Prop :=
  ∃ η ∈ Set.Ioi (0 : ℝ),
    ∀ k l, 1 ≤ k → method.active (k + 1) →
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ≤
        η →
      ∃ j,
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
              method.objective
              method.constraint
              method.basicJacobian
              method.reducedGradient
            method.initialStepSize
            β
            method.εBar
            method.maxCorrections
            method.iterate
            k
            l =
          some j

namespace GeneralizedReducedGradientMethod

/-- Helper for Chapter11 Theorem 11.3.2: on a closed ball, a `C¹` map has one uniform bound on
the operator norm of its Fréchet derivative. -/
private lemma exists_bound_norm_fderiv_on_closedBall
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F)
    (hC1 : ContDiffOn ℝ 1 f Set.univ)
    {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ M ∈ Set.Ici (0 : ℝ),
      ∀ z ∈ Metric.closedBall (0 : E) R, ‖fderiv ℝ f z‖ ≤ M := by
  have hCont :
      ContinuousOn (fun z : E ↦ ‖fderiv ℝ f z‖) (Metric.closedBall (0 : E) R) := by
    -- Restrict continuity of the derivative field to the control ball before taking its norm.
    exact
      ((hC1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).norm).mono
        (by intro z hz; simp)
  have hImageCompact :
      IsCompact ((fun z : E ↦ ‖fderiv ℝ f z‖) '' Metric.closedBall (0 : E) R) := by
    -- The derivative norm attains a maximum on the compact closed ball.
    have hBallCompact : IsCompact (Metric.closedBall (0 : E) R) :=
      isCompact_closedBall (x := (0 : E)) (r := R)
    exact hBallCompact.image_of_continuousOn hCont
  have hImageNonempty :
      ((fun z : E ↦ ‖fderiv ℝ f z‖) '' Metric.closedBall (0 : E) R).Nonempty := by
    refine ⟨‖fderiv ℝ f (0 : E)‖, ⟨0, ?_, rfl⟩⟩
    simpa [Metric.mem_closedBall] using hR
  obtain ⟨M, hMGreatest⟩ := hImageCompact.exists_isGreatest hImageNonempty
  refine ⟨M, ?_, ?_⟩
  · rcases hMGreatest.1 with ⟨z, hz, rfl⟩
    exact norm_nonneg _
  · intro z hz
    exact hMGreatest.2 ⟨z, hz, rfl⟩

/-- Helper for Chapter11 Theorem 11.3.2: the recorded accepted Step 6 steplength is positive on
continuing stages. -/
private lemma acceptedTrialStepSize_pos_of_continue
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    0 < method.acceptedTrialStepSize k := by
  -- The accepted steplength is the positive initial steplength divided by a positive dyadic
  -- factor.
  change
    0 <
      method.initialStepSize k / ((2 : ℝ) ^ method.acceptedBacktrack k)
  exact div_pos
    (method.initialStepSize_pos k hk hnext)
    (pow_pos (by norm_num) _)

/-- Helper for Chapter11 Theorem 11.3.2: the accepted trial point satisfies the modified Step 7
sufficient-decrease inequality `(11.3.5)` at every continuing stage. -/
private lemma acceptedTrialPoint_sufficientDecrease
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.objective (method.acceptedTrialPoint k) ≤
      method.objective (method.iterate k) -
        (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by
  have hAccepted := method.acceptedCorrectionAt_eq_some k hk hnext
  -- Unfold the accepted search and read off the true sufficient-decrease branch.
  rw [generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease] at hAccepted
  classical
  cases
      hFirst :
        generalizedReducedGradientStageFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.maxCorrections
          method.iterate
          k
          (method.acceptedBacktrack k)
    with
  | none =>
      simp [hFirst] at hAccepted
  | some j =>
      by_cases hDecrease :
          generalizedReducedGradientSufficientDecreaseAccepts
            method.objective
            method.iterate
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            method.reducedGradient
            method.initialStepSize
            β
            k
            (method.acceptedBacktrack k)
            j
      · have hj :
          j = method.acceptedCorrection k := by
            have hSome : some j = some (method.acceptedCorrection k) := by
              simpa [hFirst, hDecrease] using hAccepted
            exact Option.some.inj hSome
        subst hj
        -- Normalize the public accepted-point aliases only after extracting the search witness.
        simpa [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialPoint,
          GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize,
          generalizedReducedGradientSufficientDecreaseAccepts,
          generalizedReducedGradientStageTrialPoint,
          generalizedReducedGradientTrialPoint] using hDecrease
      · simp [hFirst, hDecrease] at hAccepted

/-- Helper for Chapter11 Theorem 11.3.2: on every continuing stage, the accepted Step 4/Step 5
trial point remains feasible for the equality constraints `c(x) = 0`. -/
private lemma acceptedTrialPoint_constraint_eq_zero_of_continue
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.constraint (method.acceptedTrialPoint k) = 0 := by
  have hZero :
      method.constraint (method.iterate (k + 1)) = 0 :=
    method.constraint_iterate_eq_zero_of_active
      (k + 1)
      (Nat.succ_le_succ (Nat.zero_le k))
      hnext
  rw [method.iterate_succ_eq_acceptedTrialPoint k hk hnext] at hZero
  simpa [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialPoint] using hZero

/-- Helper for Chapter11 Theorem 11.3.2: a fixed accepted correction at depth `L` forces the
recorded accepted backtracking count to be at most `L`. -/
private lemma acceptedBacktrack_le_of_existsAcceptedCorrection
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k L : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hAcceptedAtL :
      ∃ j,
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            method.objective
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            β
            method.εBar
            method.maxCorrections
            method.iterate
            k
            L =
          some j) :
    method.acceptedBacktrack k ≤ L := by
  by_contra hNotLe
  have hEarlier :
      generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
          method.objective
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          β
          method.εBar
          method.maxCorrections
          method.iterate
          k
          L =
        none :=
    method.earlierBacktrackingRejected k hk hnext L (Nat.lt_of_not_ge hNotLe)
  rcases hAcceptedAtL with ⟨j, hj⟩
  rw [hEarlier] at hj
  simp at hj

/-- Helper for Chapter11 Theorem 11.3.2: a uniform reciprocal bound on the Step 3 initial
steplengths yields a uniform positive lower bound on those steplengths along continuing stages. -/
private lemma initialStepSize_ge_uniform_of_boundedInverseNorm
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C) :
    ∃ a ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) → a ≤ method.initialStepSize k := by
  rcases hBoundedAlpha0Inv with ⟨C, hCnonneg, hCbound⟩
  refine ⟨(max C 1)⁻¹, by
    have hMaxPos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    exact inv_pos.mpr hMaxPos, ?_⟩
  intro k hk hnext
  have hαpos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hInvLeC : (method.initialStepSize k)⁻¹ ≤ C := by
    have hNorm := hCbound k hk hnext
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hαpos] at hNorm
    exact hNorm
  have hInvLeMax : (method.initialStepSize k)⁻¹ ≤ max C 1 :=
    le_trans hInvLeC (le_max_left _ _)
  have hMul : 1 ≤ method.initialStepSize k * max C 1 :=
    (inv_le_iff_one_le_mul₀' hαpos).1 hInvLeMax
  have hMaxPos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  exact (inv_le_iff_one_le_mul₀ hMaxPos).2 (by simpa [mul_comm] using hMul)

/-- Helper for Chapter11 Theorem 11.3.2: a uniform accepted backtracking depth together with a
uniform lower bound on the initial steplengths gives a uniform lower bound on the accepted
steplengths. -/
private lemma acceptedTrialStepSize_ge_uniform_of_uniformAcceptedDepth
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hUniformAcceptedDepth :
      ∃ L : ℕ,
        ∀ k, 1 ≤ k → method.active (k + 1) →
          ∃ j,
            generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
                method.objective
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                β
                method.εBar
                method.maxCorrections
                method.iterate
                k
                L =
              some j) :
    ∃ a ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) → a ≤ method.acceptedTrialStepSize k := by
  rcases initialStepSize_ge_uniform_of_boundedInverseNorm
      method hBoundedAlpha0Inv with
    ⟨a0, ha0pos, hInitLower⟩
  rcases hUniformAcceptedDepth with ⟨L, hL⟩
  refine ⟨a0 / ((2 : ℝ) ^ L), by
    exact div_pos (show 0 < a0 from ha0pos) (pow_pos (by norm_num) _), ?_⟩
  intro k hk hnext
  have hBacktrackLe :
      method.acceptedBacktrack k ≤ L :=
    acceptedBacktrack_le_of_existsAcceptedCorrection method hk hnext (hL k hk hnext)
  have hInitPos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hInitLower' : a0 ≤ method.initialStepSize k := hInitLower k hk hnext
  have hInvPow :
      (1 : ℝ) / ((2 : ℝ) ^ L) ≤ (1 : ℝ) / ((2 : ℝ) ^ method.acceptedBacktrack k) := by
    have hPowLe :
        ((2 : ℝ) ^ method.acceptedBacktrack k) ≤ ((2 : ℝ) ^ L) := by
      exact pow_le_pow_right₀ (by norm_num) hBacktrackLe
    exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) hPowLe
  have hScaledInv :
      method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ L)) ≤
        method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ method.acceptedBacktrack k)) :=
    mul_le_mul_of_nonneg_left hInvPow hInitPos.le
  have hScaledBase :
      a0 * ((1 : ℝ) / ((2 : ℝ) ^ L)) ≤
        method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ L)) :=
    mul_le_mul_of_nonneg_right hInitLower' (by positivity)
  -- First lower the numerator using the uniform initial-step bound, then enlarge the reciprocal
  -- factor using `acceptedBacktrack k ≤ L`.
  calc
    a0 / ((2 : ℝ) ^ L) = a0 * ((1 : ℝ) / ((2 : ℝ) ^ L)) := by ring
    _ ≤ method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ L)) := hScaledBase
    _ ≤ method.initialStepSize k * ((1 : ℝ) / ((2 : ℝ) ^ method.acceptedBacktrack k)) :=
      hScaledInv
    _ = method.acceptedTrialStepSize k := by
      simp [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize,
        generalizedReducedGradientTrialStepSize, div_eq_mul_inv]

/-- Helper for Chapter11 Theorem 11.3.2: once the accepted steplengths are uniformly bounded
below, the modified Step 7 sufficient-decrease inequality yields a uniform quadratic lower bound
on each recorded objective drop. -/
private lemma acceptedObjectiveDrop_ge_reducedGradientNormSq_of_uniformAcceptedDepth
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hUniformAcceptedDepth :
      ∃ L : ℕ,
        ∀ k, 1 ≤ k → method.active (k + 1) →
          ∃ j,
            generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
                method.objective
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                β
                method.εBar
                method.maxCorrections
                method.iterate
                k
                L =
              some j)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        A * ‖method.reducedGradient k‖ ^ (2 : ℕ) ≤
          method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  rcases
      acceptedTrialStepSize_ge_uniform_of_uniformAcceptedDepth
        method hBoundedAlpha0Inv hUniformAcceptedDepth with
    ⟨a, hapos, hStepLower⟩
  refine ⟨a * β / 2, by
    have ha : 0 < a := hapos
    exact div_pos (mul_pos ha hβ.1) (by norm_num), ?_⟩
  intro k hk hnext
  have hSuff := acceptedTrialPoint_sufficientDecrease method hk hnext
  have hStepLe :
      (a * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 ≤
        (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by
    have hCore :
        a * β * ‖method.reducedGradient k‖ ^ (2 : ℕ) ≤
          method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
      have hStepScaled :
          a * (β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) ≤
            method.acceptedTrialStepSize k * (β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_right
          (hStepLower k hk hnext)
          (mul_nonneg hβ.1.le (by positivity))
      simpa [mul_assoc, mul_left_comm, mul_comm] using hStepScaled
    exact div_le_div_of_nonneg_right hCore (by norm_num : (0 : ℝ) ≤ 2)
  have hIterateEq :
      method.iterate (k + 1) = method.acceptedTrialPoint k :=
    method.iterate_succ_eq_acceptedTrialPoint k hk hnext
  -- Rewrite the next iterate as the accepted trial point and compare the guaranteed drop.
  have hDrop :
      (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 ≤
        method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
    rw [hIterateEq]
    linarith
  calc
    (a * β / 2) * ‖method.reducedGradient k‖ ^ (2 : ℕ)
        = (a * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by ring
    _ ≤ (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := hStepLe
    _ ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := hDrop

/-- Helper for Chapter11 Theorem 11.3.2: the continuing zero-tolerance regime forces each
accepted sufficient-decrease step to lower the objective strictly along the shifted tail. -/
private lemma objectiveStrictDecrease_succ
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    ∀ k : ℕ, method.objective (method.iterate (k + 2)) <
      method.objective (method.iterate (k + 1)) := by
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hnext : method.active (k + 2) :=
    hNonterminating (k + 2) (Nat.succ_le_succ (Nat.zero_le (k + 1)))
  have hSuff := acceptedTrialPoint_sufficientDecrease method hk hnext
  have hStepPos : 0 < method.acceptedTrialStepSize (k + 1) :=
    acceptedTrialStepSize_pos_of_continue method hk hnext
  have hGradPos : 0 < ‖method.reducedGradient (k + 1)‖ := by
    have hActiveSucc :
        (1 ≤ k + 1 → method.active (k + 2)) ↔
          method.active (k + 1) ∧ method.ε < ‖method.reducedGradient (k + 1)‖ := by
      simpa using method.active_succ_iff (k + 1)
    have hContinue := hActiveSucc.mp (fun _ ↦ hnext)
    rw [hε] at hContinue
    exact hContinue.2
  have hPenaltyPos :
      0 <
        (method.acceptedTrialStepSize (k + 1) * β *
            ‖method.reducedGradient (k + 1)‖ ^ (2 : ℕ)) / 2 := by
    have hNormSqPos : 0 < ‖method.reducedGradient (k + 1)‖ ^ (2 : ℕ) := by
      positivity
    exact div_pos (mul_pos (mul_pos hStepPos hβ.1) hNormSqPos) (by norm_num)
  -- Replace the next iterate by the accepted trial point and use positivity of the
  -- sufficient-decrease penalty.
  calc
    method.objective (method.iterate (k + 2))
        = method.objective (method.acceptedTrialPoint (k + 1)) := by
            simpa [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialPoint] using
              congrArg method.objective
                (method.iterate_succ_eq_acceptedTrialPoint (k + 1) hk hnext)
    _ < method.objective (method.iterate (k + 1)) := by
      linarith

/-- Helper for Chapter11 Theorem 11.3.2: if the objective values do not tend to `-∞`, then the
shifted sufficient-decrease objective tail converges to a finite lower bound. -/
private lemma objectiveTailConverges_of_notAtBot
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    ∃ l : ℝ,
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) atTop (nhds l) ∧
        ∀ k : ℕ, l ≤ method.objective (method.iterate (k + 1)) := by
  have hanti : Antitone (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) := by
    -- Convert one-step strict decrease into an antitone shifted tail.
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact (objectiveStrictDecrease_succ method hβ hε hNonterminating k).le
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨l, hl⟩
  · exact False.elim <| hObjective <| (Filter.tendsto_add_atTop_iff_nat 1).mp hbot
  · refine ⟨l, hl, ?_⟩
    intro N
    by_contra hLower
    let m : ℝ := (method.objective (method.iterate (N + 1)) + l) / 2
    have hObj_lt_m : method.objective (method.iterate (N + 1)) < m := by
      dsimp [m]
      linarith
    have hm_lt_l : m < l := by
      dsimp [m]
      linarith
    have hEventuallyUpper :
        ∀ᶠ k : ℕ in atTop, method.objective (method.iterate (k + 1)) < m := by
      -- Once the antitone tail drops below `m`, it stays below `m`.
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro k hk
      exact lt_of_le_of_lt (hanti hk) hObj_lt_m
    have hEventuallyLower :
        ∀ᶠ k : ℕ in atTop, m < method.objective (method.iterate (k + 1)) := by
      -- The tail limit lies in every right neighborhood of `l`.
      exact hl.eventually (Ioi_mem_nhds hm_lt_l)
    rcases Filter.eventually_atTop.1 hEventuallyUpper with ⟨K₁, hK₁⟩
    rcases Filter.eventually_atTop.1 hEventuallyLower with ⟨K₂, hK₂⟩
    have hUpperAtMax :
        method.objective (method.iterate (max K₁ K₂ + 1)) < m :=
      hK₁ (max K₁ K₂) (le_max_left _ _)
    have hLowerAtMax :
        m < method.objective (method.iterate (max K₁ K₂ + 1)) :=
      hK₂ (max K₁ K₂) (le_max_right _ _)
    exact (not_lt_of_ge hUpperAtMax.le) hLowerAtMax

/-- Helper for Chapter11 Theorem 11.3.2: on the non-`atBot` branch, the shifted objective drops
`f(x_{k+1}) - f(x_{k+2})` tend to `0`. -/
private lemma shiftedObjectiveDrop_tendsto_zero_of_notAtBot
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    Tendsto
        (fun i : ℕ ↦
          method.objective (method.iterate (i + 1)) -
            method.objective (method.iterate (i + 2)))
        atTop
        (nhds (0 : ℝ)) := by
  rcases objectiveTailConverges_of_notAtBot
      method hβ hε hNonterminating hObjective with
    ⟨l, hl, _hlower⟩
  have hTailObjective :
      Tendsto (fun i : ℕ ↦ method.objective (method.iterate (i + 2))) atTop (nhds l) := by
    -- Shift the convergent tail once more so both consecutive objective values share the same
    -- limit.
    refine Tendsto.congr' ?_ (hl.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun i ↦ by simp [Nat.add_assoc]
  -- Consecutive values of a convergent real tail differ by a quantity tending to `0`.
  simpa using hl.sub hTailObjective

/-- Helper for Chapter11 Theorem 11.3.2: on the non-`atBot` branch, the recorded accepted Step 6
quantity `αₖ * ‖g̃ₖ‖²` tends to `0`. -/
private lemma acceptedTrialStepMulSq_tendsto_zero_of_notAtBot
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    Tendsto
        (fun k : ℕ ↦
          method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
        atTop
        (nhds (0 : ℝ)) := by
  have hDropTendstoZero :
      Tendsto
          (fun i : ℕ ↦
            method.objective (method.iterate (i + 1)) -
              method.objective (method.iterate (i + 2)))
          atTop
          (nhds (0 : ℝ)) :=
    shiftedObjectiveDrop_tendsto_zero_of_notAtBot
      method
      hβ
      hε
      hNonterminating
      hObjective
  have hShiftedAccepted :
      Tendsto
          (fun i : ℕ ↦
            method.acceptedTrialStepSize (i + 1) * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
          atTop
          (nhds (0 : ℝ)) := by
    rw [Metric.tendsto_atTop] at hDropTendstoZero ⊢
    intro ε hεpos
    have hβhalfPos : 0 < β / 2 := by
      nlinarith [hβ.1]
    rcases hDropTendstoZero ((β / 2) * ε) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun i hi ↦ ?_⟩
    let a : ℝ := method.acceptedTrialStepSize (i + 1) * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)
    let drop : ℝ :=
      method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
    have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hnext : method.active (i + 2) :=
      hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    have hSuff := acceptedTrialPoint_sufficientDecrease method hi1 hnext
    have hIterateEq :
        method.objective (method.acceptedTrialPoint (i + 1)) =
          method.objective (method.iterate (i + 2)) := by
      -- Rewrite the accepted trial point to the next iterate in the public objective spelling.
      simpa [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialPoint] using
        (congrArg method.objective
          (method.iterate_succ_eq_acceptedTrialPoint (i + 1) hi1 hnext)).symm
    have hScaledLeDrop : (β / 2) * a ≤ drop := by
      rw [hIterateEq] at hSuff
      dsimp [a, drop] at *
      nlinarith
    have hDropNonneg : 0 ≤ drop := by
      dsimp [drop]
      exact sub_nonneg.mpr (objectiveStrictDecrease_succ method hβ hε hNonterminating i).le
    have hDropLt :
        drop < (β / 2) * ε := by
      simpa [drop, Real.dist_eq, abs_of_nonneg hDropNonneg] using hN i hi
    have hScaledLt : (β / 2) * a < (β / 2) * ε := lt_of_le_of_lt hScaledLeDrop hDropLt
    have hAcceptedPos : 0 < method.acceptedTrialStepSize (i + 1) :=
      acceptedTrialStepSize_pos_of_continue method hi1 hnext
    have hANonneg : 0 ≤ a := by
      dsimp [a]
      exact mul_nonneg hAcceptedPos.le (pow_nonneg (norm_nonneg _) _)
    have hALt : a < ε := by
      nlinarith
    -- The recorded accepted quantity is nonnegative, so its distance to `0` is just itself.
    change |a - 0| < ε
    simpa [abs_of_nonneg hANonneg] using hALt
  -- Remove the harmless one-step shift to recover the original accepted-step sequence.
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hShiftedAccepted

/-- Helper for Chapter11 Theorem 11.3.2: the shifted sufficient-decrease objective drops
telescope exactly over `Finset.range (N + 1)`. -/
private lemma objectiveDropSum_range_eq
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β) :
    ∀ N : ℕ,
      Finset.sum (Finset.range (N + 1))
        (fun i ↦ method.objective (method.iterate (i + 1)) -
          method.objective (method.iterate (i + 2))) =
        method.objective (method.iterate 1) - method.objective (method.iterate (N + 2)) := by
  intro N
  induction N with
  | zero =>
      -- The first partial sum contains only the initial objective drop.
      simp
  | succ N ih =>
      -- Append the next tail drop and cancel the middle objective value.
      calc
        Finset.sum (Finset.range (N + 1 + 1))
            (fun i ↦ method.objective (method.iterate (i + 1)) -
              method.objective (method.iterate (i + 2))) =
          Finset.sum (Finset.range (N + 1))
            (fun i ↦ method.objective (method.iterate (i + 1)) -
              method.objective (method.iterate (i + 2))) +
                (method.objective (method.iterate (N + 2)) -
                  method.objective (method.iterate (N + 3))) := by
                rw [Finset.sum_range_succ]
        _ = (method.objective (method.iterate 1) - method.objective (method.iterate (N + 2))) +
              (method.objective (method.iterate (N + 2)) -
                method.objective (method.iterate (N + 3))) := by
                  rw [ih]
        _ = method.objective (method.iterate 1) - method.objective (method.iterate (N + 3)) := by
              ring

/-- Helper for Chapter11 Theorem 11.3.2: a uniform quadratic lower bound on the objective drops
forces the shifted reduced-gradient norms to converge to `0` on the non-`atBot` branch. -/
private lemma tendsto_shiftedReducedGradientNorm_zero_of_objectiveDropLower
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot)
    (hDropLower :
      ∃ A ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) →
          A * ‖method.reducedGradient k‖ ^ (2 : ℕ) ≤
            method.objective (method.iterate k) - method.objective (method.iterate (k + 1))) :
    Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
  rcases objectiveTailConverges_of_notAtBot
      method hβ hε hNonterminating hObjective with
    ⟨l, hl, _hlower⟩
  rcases hDropLower with ⟨A, hApos, hDropLower⟩
  let drop : ℕ → ℝ := fun i ↦
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
  have hDropNonneg : ∀ i, 0 ≤ drop i := by
    intro i
    dsimp [drop]
    exact sub_nonneg.mpr
      (objectiveStrictDecrease_succ method hβ hε hNonterminating i).le
  have hTailObjective :
      Tendsto (fun N : ℕ ↦ method.objective (method.iterate (N + 2))) atTop (nhds l) := by
    -- Shift the convergent tail once more to match the telescoping identity.
    refine Tendsto.congr' ?_ (hl.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun N ↦ by simp [Nat.add_assoc]
  have hDropSumsShifted :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range (N + 1)) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Telescope the finite sums and pass to the limit of the shifted tail objective values.
    have hGapTendsto :
        Tendsto
            (fun N : ℕ ↦
              method.objective (method.iterate 1) -
                method.objective (method.iterate (N + 2)))
            atTop
            (nhds (method.objective (method.iterate 1) - l)) :=
      tendsto_const_nhds.sub hTailObjective
    refine Tendsto.congr' ?_ hGapTendsto
    exact Filter.Eventually.of_forall fun N ↦
      (objectiveDropSum_range_eq method N).symm
  have hDropSums :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range N) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Remove the harmless one-step shift so `hasSum_iff_tendsto_nat_of_nonneg` applies
    -- directly.
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hDropSumsShifted
  have hDropSummable : Summable drop := by
    exact
      ((hasSum_iff_tendsto_nat_of_nonneg hDropNonneg
        (method.objective (method.iterate 1) - l)).2 hDropSums).summable
  let scaledSq : ℕ → ℝ := fun i ↦ A * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)
  have hScaledSqNonneg : ∀ i, 0 ≤ scaledSq i := by
    intro i
    dsimp [scaledSq]
    exact mul_nonneg (show 0 ≤ A from (show 0 < A from hApos).le) (by positivity)
  have hScaledSqLe : ∀ i, scaledSq i ≤ drop i := by
    intro i
    have hi : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hnext : method.active (i + 2) :=
      hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    simpa [scaledSq, drop] using hDropLower (i + 1) hi hnext
  have hScaledSqSummable : Summable scaledSq := by
    exact Summable.of_nonneg_of_le hScaledSqNonneg hScaledSqLe hDropSummable
  have hAne : A ≠ 0 := (show 0 < A from hApos).ne'
  have hSqSummable :
      Summable (fun i ↦ ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) := by
    simpa [scaledSq] using (summable_mul_left_iff hAne).1 hScaledSqSummable
  have hSqTendstoZero :
      Tendsto (fun i ↦ ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) atTop (nhds (0 : ℝ)) := by
    exact Summable.tendsto_atTop_zero hSqSummable
  -- Recover the norm from its square by composing with `Real.sqrt`.
  have hSqrt :
      Tendsto
          ((fun x : ℝ ↦ Real.sqrt x) ∘ fun i ↦ ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
          atTop
          (nhds (0 : ℝ)) := by
    have hCont : ContinuousAt (fun x : ℝ ↦ Real.sqrt x) 0 :=
      Real.continuous_sqrt.continuousAt
    simpa using hCont.tendsto.comp hSqTendstoZero
  refine Tendsto.congr' ?_ hSqrt
  exact Filter.Eventually.of_forall fun i ↦ by
    rw [Function.comp]
    simpa [pow_two] using
      (Real.sqrt_sq_eq_abs ‖method.reducedGradient (i + 1)‖)

/-- Helper for Chapter11 Theorem 11.3.2: relate the stage-local residual-acceptance predicate to
the search-level residual-acceptance predicate used by the modified sufficient-decrease method. -/
private lemma residualAcceptsAt_iff_stageResidualAccepts
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l j : ℕ) :
    generalizedReducedGradientResidualAcceptsAt
        method.constraint
        method.εBar
        (fun _ ↦ method.basicJacobian k)
        (fun _ ↦ method.reducedGradient k)
        (fun _ ↦ method.initialStepSize k)
        (method.iterate k)
        l
        j ↔
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j := by
  -- Normalize the stage aliases so both residual tests talk about the same trial point.
  simp [generalizedReducedGradientResidualAccepts, generalizedReducedGradientResidualAcceptsAt,
    generalizedReducedGradientTrialPointAt, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize]

/-- Helper for Chapter11 Theorem 11.3.2: if `j` is the first residual-acceptable correction in
the auxiliary Step 5 window `jStart, ..., jStart + remaining - 1`, then the auxiliary search
returns exactly `some j`. -/
private lemma firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ) :
    ∀ jStart remaining j : ℕ,
      jStart ≤ j →
      j < jStart + remaining →
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j →
      (∀ i, jStart ≤ i → i < j →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            i) →
      generalizedReducedGradientFirstResidualAcceptedCorrectionAux
          method.constraint
          method.εBar
          (fun _ ↦ method.basicJacobian k)
          (fun _ ↦ method.reducedGradient k)
          (fun _ ↦ method.initialStepSize k)
          (method.iterate k)
          l
          jStart
          remaining =
        some j := by
  intro jStart remaining j
  induction remaining generalizing jStart j with
  | zero =>
      intro hjLower hjUpper _hResidual _hEarlier
      have hjUpper' : j < jStart := by
        simpa using hjUpper
      exact (not_lt_of_ge hjLower hjUpper').elim
  | succ remaining ih =>
      intro hjLower hjUpper hResidual hEarlier
      by_cases hCurrent :
          generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            jStart
      · -- If the current correction already passes the residual test, minimality forces
        -- `j = jStart`.
        have hEq : j = jStart := by
          by_contra hEq
          have hjStart_lt_j : jStart < j := lt_of_le_of_ne hjLower (Ne.symm hEq)
          exact (hEarlier jStart le_rfl hjStart_lt_j hCurrent).elim
        subst hEq
        have hCurrentAt :
            generalizedReducedGradientResidualAcceptsAt
              method.constraint
              method.εBar
              (fun _ ↦ method.basicJacobian k)
              (fun _ ↦ method.reducedGradient k)
              (fun _ ↦ method.initialStepSize k)
              (method.iterate k)
              l
              j := (residualAcceptsAt_iff_stageResidualAccepts method k l j).2 hCurrent
        simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hCurrentAt]
      · -- Otherwise the auxiliary search skips `jStart` and recurses to `jStart + 1`.
        have hjStart_lt_j : jStart < j := by
          by_contra hNotLt
          have hj_le_jStart : j ≤ jStart := Nat.not_lt.mp hNotLt
          have hEq : j = jStart := le_antisymm hj_le_jStart hjLower
          subst hEq
          exact hCurrent hResidual
        have hjLower' : jStart + 1 ≤ j := Nat.succ_le_of_lt hjStart_lt_j
        have hjUpper' : j < (jStart + 1) + remaining := by
          omega
        have hEarlier' :
            ∀ i, jStart + 1 ≤ i → i < j →
              ¬ generalizedReducedGradientResidualAccepts
                  method.constraint
                  method.εBar
                  (generalizedReducedGradientStageTrialBasic
                    method.constraint
                    method.basicJacobian
                    method.reducedGradient
                    method.initialStepSize
                    method.iterate)
                  (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize)
                  k
                  l
                  i := by
          intro i hiLower hiLt
          exact hEarlier i (le_trans (Nat.le_succ _) hiLower) hiLt
        have hTail :=
          ih (jStart + 1) j hjLower' hjUpper' hResidual hEarlier'
        have hCurrentAt :
            ¬ generalizedReducedGradientResidualAcceptsAt
                method.constraint
                method.εBar
                (fun _ ↦ method.basicJacobian k)
                (fun _ ↦ method.reducedGradient k)
                (fun _ ↦ method.initialStepSize k)
                (method.iterate k)
                l
                jStart := by
          simpa [residualAcceptsAt_iff_stageResidualAccepts method k l jStart] using hCurrent
        simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hCurrentAt, hTail]

/-- Helper for Chapter11 Theorem 11.3.2: any residual-acceptable Step 5 correction in the
public window `1, ..., method.maxCorrections` forces the public Step 5 search to return some
correction count. -/
private lemma firstResidualAcceptedCorrection_eq_some_of_exists_residualAccepts
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l j : ℕ}
    (hjLower : 1 ≤ j)
    (hjUpper : j ≤ method.maxCorrections)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j) :
    ∃ j0,
      generalizedReducedGradientStageFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.maxCorrections
          method.iterate
          k
          l =
        some j0 := by
  classical
  let P : ℕ → Prop := fun j0 ↦
    1 ≤ j0 ∧
      j0 ≤ method.maxCorrections ∧
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        j0
  have hExists : ∃ j0, P j0 := ⟨j, hjLower, hjUpper, hResidual⟩
  let j0 := Nat.find hExists
  have hj0Spec : P j0 := Nat.find_spec hExists
  refine ⟨j0, ?_⟩
  -- Pick the minimal residual-acceptable correction so the exact auxiliary-search lemma applies.
  have hEarlier :
      ∀ i, 1 ≤ i → i < j0 →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            i := by
    intro i hiLower hiLt hResidualI
    have hiMem : P i := ⟨hiLower, le_trans (Nat.le_of_lt hiLt) hj0Spec.2.1, hResidualI⟩
    exact (not_le_of_gt hiLt) (Nat.find_min' hExists hiMem)
  have hj0Upper' : j0 < 1 + method.maxCorrections := by
    omega
  have hAux :=
    firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
      1
      method.maxCorrections
      j0
      hj0Spec.1
      hj0Upper'
      hj0Spec.2.2
      hEarlier
  simpa [generalizedReducedGradientStageFirstResidualAcceptedCorrection,
    generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux

/-- Helper for Chapter11 Theorem 11.3.2: if the very first public Step 5 correction `j = 1`
already satisfies the residual test, then the public Step 5 search returns `some 1`. -/
private lemma firstResidualAcceptedCorrection_eq_some_one_of_residualAccepts_one
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        1) :
    generalizedReducedGradientStageFirstResidualAcceptedCorrection
        method.constraint
        method.εBar
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.maxCorrections
        method.iterate
        k
        l =
      some 1 := by
  -- Start the auxiliary Step 5 search at `jStart = 1`; there are no earlier positive
  -- corrections to rule out.
  have hUpper : 1 < 1 + method.maxCorrections := by
    simpa using method.maxCorrections_pos
  have hAux :=
    firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
      1
      method.maxCorrections
      1
      le_rfl
      hUpper
      hResidual
      (by
        intro i hiLower hiLt
        omega)
  simpa [generalizedReducedGradientStageFirstResidualAcceptedCorrection,
    generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux

/-- Helper for Chapter11 Theorem 11.3.2: if `j = 1` is already the first residual-acceptable
Step 5 correction and it satisfies the modified Step 7 sufficient-decrease inequality, then the
modified Step 6/Step 7 search accepts `j = 1`. -/
private lemma acceptedCorrection_eq_some_one_of_step5_one_and_sufficientDecrease
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        1)
    (hDecrease :
      generalizedReducedGradientSufficientDecreaseAccepts
        method.objective
        method.iterate
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        method.reducedGradient
        method.initialStepSize
        β
        k
        l
        1) :
    generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
        method.objective
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        β
        method.εBar
        method.maxCorrections
        method.iterate
        k
        l =
      some 1 := by
  have hFirst :
      generalizedReducedGradientStageFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.maxCorrections
          method.iterate
          k
          l =
        some 1 :=
    firstResidualAcceptedCorrection_eq_some_one_of_residualAccepts_one method k l hResidual
  -- Once the Step 5 search returns `1`, the modified Step 7 branch accepts exactly when the
  -- sufficient-decrease predicate is true at that same witness.
  rw [generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease, hFirst]
  simp [hDecrease]

/-- Helper for Chapter11 Theorem 11.3.2: once the explicit first Step 5 correction passes both
the residual test and the modified Step 7 sufficient-decrease test, the owner-level search
already has an accepted-correction witness. -/
private lemma acceptedCorrection_exists_of_step5_one_and_sufficientDecrease
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        k
        l
        1)
    (hDecrease :
      generalizedReducedGradientSufficientDecreaseAccepts
        method.objective
        method.iterate
        (generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate)
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize)
        method.reducedGradient
        method.initialStepSize
        β
        k
        l
        1) :
    ∃ j,
      generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
          method.objective
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          β
          method.εBar
          method.maxCorrections
          method.iterate
          k
          l =
        some j := by
  -- Package the explicit `j = 1` acceptance theorem into the existential form used by the
  -- remaining owner-level threshold lemma.
  refine ⟨1, ?_⟩
  exact
    acceptedCorrection_eq_some_one_of_step5_one_and_sufficientDecrease
      method
      k
      l
      hResidual
      hDecrease

/-- Helper for Chapter11 Theorem 11.3.2: the analytic threshold on
`generalizedReducedGradientTrialStepSize (αₖ⁽⁰⁾) l * ‖g̃ₖ‖` forces the recorded accepted
steplength product to dominate `min (αₖ⁽⁰⁾ * ‖g̃ₖ‖) (η / 2)`. -/
private lemma
    GeneralizedReducedGradientSufficientDecreaseMethod.acceptedStepMulNorm_ge_min_initial_or_threshold
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hThreshold : method.HasUniformAcceptanceThreshold) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        min (method.initialStepSize k * ‖method.reducedGradient k‖) (η / 2) ≤
          method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := by
  rcases hThreshold with ⟨η, hηpos, hThreshold⟩
  refine ⟨η, hηpos, ?_⟩
  intro k hk hnext
  by_cases hBacktrackZero : method.acceptedBacktrack k = 0
  · -- If the accepted depth is `0`, the accepted steplength is the initial steplength itself.
    simpa [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize,
      generalizedReducedGradientTrialStepSize, hBacktrackZero] using
      (min_le_left
        (method.initialStepSize k * ‖method.reducedGradient k‖)
        (η / 2))
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hBacktrackZero
    have hRejected :
        generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
            method.objective
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            β
            method.εBar
            method.maxCorrections
            method.iterate
            k
            m =
          none := by
      have hmLt : m < method.acceptedBacktrack k := by
        rw [hm]
        exact Nat.lt_succ_self m
      exact method.earlierBacktrackingRejected k hk hnext m hmLt
    have hEtaHalfLe :
        η / 2 ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := by
      by_contra hNotLe
      have hAcceptedLt : method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ < η / 2 :=
        lt_of_not_ge hNotLe
      have hPrevLt :
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) m *
              ‖method.reducedGradient k‖ <
            η := by
        have hRewrite :
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) m *
                ‖method.reducedGradient k‖ =
              2 * (method.acceptedTrialStepSize k * ‖method.reducedGradient k‖) := by
          -- One less backtracking step doubles the recorded accepted steplength.
          simp [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize,
            generalizedReducedGradientTrialStepSize, hm]
          ring
        rw [hRewrite]
        nlinarith
      rcases hThreshold k m hk hnext hPrevLt.le with ⟨j, hj⟩
      rw [hRejected] at hj
      simp at hj
    calc
      min (method.initialStepSize k * ‖method.reducedGradient k‖) (η / 2)
          ≤ η / 2 := min_le_right _ _
      _ ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := hEtaHalfLe

/-- Helper for Chapter11 Theorem 11.3.2: the threshold acceptance bridge and the modified Step 7
sufficient-decrease inequality give a mixed lower bound on each recorded objective drop. -/
private lemma
    GeneralizedReducedGradientSufficientDecreaseMethod.acceptedObjectiveDrop_ge_min_initialMulSq_or_norm
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hThreshold : method.HasUniformAcceptanceThreshold)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        C *
            min
              (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
              (‖method.reducedGradient k‖) ≤
          method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  -- Route correction: the old fixed-depth route was too strong. The stable owner-level target
  -- is the mixed drop estimate that only depends on `min (αₖ⁽⁰⁾ * ‖g̃ₖ‖²) ‖g̃ₖ‖`.
  rcases
      acceptedStepMulNorm_ge_min_initial_or_threshold method
        hThreshold with
    ⟨η, hηpos, hStepLower⟩
  have hEtaPos : 0 < η := hηpos
  let t : ℝ := min (1 : ℝ) (η / 2)
  have hcNonneg : 0 ≤ η / 2 := by
    nlinarith [hEtaPos]
  refine ⟨β * t / 2, by
    have htpos : 0 < t := by
      dsimp [t]
      exact lt_min zero_lt_one (by nlinarith [hEtaPos])
    exact div_pos (mul_pos hβ.1 htpos) (by norm_num), ?_⟩
  intro k hk hnext
  have hSuff := acceptedTrialPoint_sufficientDecrease method hk hnext
  have hStepPos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hNormNonneg : 0 ≤ ‖method.reducedGradient k‖ := norm_nonneg _
  let g : ℝ := ‖method.reducedGradient k‖
  let α : ℝ := method.initialStepSize k
  let c : ℝ := η / 2
  let s : ℝ := method.acceptedTrialStepSize k
  have hProdLower : min (α * g) c ≤ s * g := by
    simpa [g, α, c, s] using hStepLower k hk hnext
  have hProdScaled :
      (β / 2) * (g * min (α * g) c) ≤ (s * β * g ^ (2 : ℕ)) / 2 := by
    have hMul :
        g * min (α * g) c ≤ g * (s * g) := by
      exact mul_le_mul_of_nonneg_left hProdLower hNormNonneg
    have hβhalfNonneg : 0 ≤ β / 2 := by
      nlinarith [hβ.1]
    have hScaled :
        (β / 2) * (g * min (α * g) c) ≤
          (β / 2) * (g * (s * g)) :=
      mul_le_mul_of_nonneg_left hMul hβhalfNonneg
    calc
      (β / 2) * (g * min (α * g) c)
          ≤ (β / 2) * (g * (s * g)) := hScaled
      _ = (s * β * g ^ (2 : ℕ)) / 2 := by
        dsimp [g]
        ring
  have hDrop :
      (s * β * g ^ (2 : ℕ)) / 2 ≤
        method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
    have hIterateEq :
        method.iterate (k + 1) = method.acceptedTrialPoint k :=
      method.iterate_succ_eq_acceptedTrialPoint k hk hnext
    rw [← hIterateEq] at hSuff
    nlinarith
  have hMinNonneg :
      0 ≤ min (α * g ^ (2 : ℕ)) g := by
    exact le_min (mul_nonneg hStepPos.le (pow_nonneg hNormNonneg _)) hNormNonneg
  have htNonneg : 0 ≤ t := by
    dsimp [t]
    exact le_min (show (0 : ℝ) ≤ 1 by norm_num) hcNonneg
  have htLeOne : t ≤ 1 := by
    dsimp [t]
    exact min_le_left _ _
  have htLeC : t ≤ c := by
    dsimp [t]
    exact min_le_right _ _
  have hMixedLe :
      t * min (α * g ^ (2 : ℕ)) g ≤
        min (α * g ^ (2 : ℕ)) (c * g) := by
    apply le_min
    · calc
        t * min (α * g ^ (2 : ℕ)) g
            ≤ 1 * min (α * g ^ (2 : ℕ)) g := by
              gcongr
        _ = min (α * g ^ (2 : ℕ)) g := by ring
        _ ≤ α * g ^ (2 : ℕ) := min_le_left _ _
    · calc
        t * min (α * g ^ (2 : ℕ)) g
            ≤ c * min (α * g ^ (2 : ℕ)) g := by
              gcongr
        _ ≤ c * g := by
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hcNonneg
  have hRewriteMin :
      min (α * g ^ (2 : ℕ)) (c * g) = g * min (α * g) c := by
    rw [mul_min_of_nonneg _ _ hNormNonneg]
    have hLeft : α * g ^ (2 : ℕ) = g * (α * g) := by ring
    have hRight : c * g = g * c := by ring
    rw [hLeft, hRight]
  calc
    (β * t / 2) * min (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
        (‖method.reducedGradient k‖)
        = (β / 2) * (t * min (α * g ^ (2 : ℕ)) g) := by
            dsimp [t, α, g]
            ring
    _ ≤ (β / 2) * min (α * g ^ (2 : ℕ)) (c * g) := by
      exact mul_le_mul_of_nonneg_left hMixedLe (by nlinarith [hβ.1])
    _ = (β / 2) * (g * min (α * g) c) := by rw [hRewriteMin]
    _ ≤ (s * β * g ^ (2 : ℕ)) / 2 := hProdScaled
    _ ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := hDrop

/-- Helper for Chapter11 Theorem 11.3.2: if the shifted reduced-gradient norms fail to converge
to `0`, then some positive lower bound occurs frequently along the shifted tail. -/
private lemma frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hNot :
      ¬ Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ))) :
    ∃ ε > 0, ∃ᶠ i : ℕ in atTop, ε ≤ ‖method.reducedGradient (i + 1)‖ := by
  -- Failure of metric convergence to `0` yields a positive lower bound infinitely often.
  rw [Metric.tendsto_nhds] at hNot
  push Not at hNot
  rcases hNot with ⟨ε, hε, hFreq⟩
  refine ⟨ε, hε, ?_⟩
  exact hFreq.mono fun i hi ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hi

/-- Helper for Chapter11 Theorem 11.3.2: on a large-gradient stage, a sufficiently small
recorded accepted product `αₖ * ‖g̃ₖ‖²` rules out `acceptedBacktrack k = 0`. -/
private lemma acceptedBacktrack_ne_zero_of_smallAcceptedStepMulSq
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k : ℕ} {a δ : ℝ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hInitLower : a ≤ method.initialStepSize k)
    (hδpos : 0 < δ)
    (hGradLower : δ ≤ ‖method.reducedGradient k‖)
    (hSmall :
      method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ) <
        a * δ ^ (2 : ℕ)) :
    method.acceptedBacktrack k ≠ 0 := by
  intro hBacktrackZero
  have hAcceptedEq :
      method.acceptedTrialStepSize k = method.initialStepSize k := by
    simp [GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize,
      generalizedReducedGradientTrialStepSize, hBacktrackZero]
  have hStepPos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
  have hSqLower :
      a * δ ^ (2 : ℕ) ≤
        method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
    have hDeltaSqLe :
        δ ^ (2 : ℕ) ≤ ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
      gcongr
    calc
      a * δ ^ (2 : ℕ) ≤ method.initialStepSize k * δ ^ (2 : ℕ) := by
        gcongr
      _ ≤ method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hDeltaSqLe hStepPos.le
      _ = method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
        rw [hAcceptedEq]
  exact (not_lt_of_ge hSqLower) hSmall

/-- Helper for Chapter11 Theorem 11.3.2: once `acceptedBacktrack k ≠ 0`, the predecessor
backtracking step is exactly twice the recorded accepted Step 6 steplength. -/
private lemma predecessorTrialStepMul_le_of_largeGradient
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k : ℕ} {δ : ℝ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hδpos : 0 < δ)
    (hGradLower : δ ≤ ‖method.reducedGradient k‖)
    (hBacktrackNe : method.acceptedBacktrack k ≠ 0) :
    generalizedReducedGradientTrialStepSize
        (method.initialStepSize k)
        (method.acceptedBacktrack k - 1) *
        ‖method.reducedGradient k‖ ≤
      (2 / δ) *
        (method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hBacktrackNe
  let s : ℝ := method.acceptedTrialStepSize k
  let g : ℝ := ‖method.reducedGradient k‖
  have hRewrite :
      generalizedReducedGradientTrialStepSize
          (method.initialStepSize k)
          (method.acceptedBacktrack k - 1) *
          ‖method.reducedGradient k‖ =
        2 * (s * g) := by
    -- One less halving doubles the recorded accepted steplength.
    simp [s, g, GeneralizedReducedGradientSufficientDecreaseMethod.acceptedTrialStepSize,
      generalizedReducedGradientTrialStepSize, hm]
    ring
  have hStepNonneg : 0 ≤ s := by
    dsimp [s]
    exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
  have hCore :
      2 * (s * g) ≤ (2 / δ) * (s * g ^ (2 : ℕ)) := by
    have hScaledNonneg : 0 ≤ 2 * (s * g) := by
      nlinarith [hStepNonneg, norm_nonneg (method.reducedGradient k)]
    have hMul :
        (2 * (s * g)) * δ ≤ 2 * (s * g ^ (2 : ℕ)) := by
      calc
        (2 * (s * g)) * δ ≤ (2 * (s * g)) * g := by
          exact mul_le_mul_of_nonneg_left hGradLower hScaledNonneg
        _ = 2 * (s * g ^ (2 : ℕ)) := by ring
    have hDiv :
        2 * (s * g) ≤ (2 * (s * g ^ (2 : ℕ))) / δ := by
      exact (le_div_iff₀ hδpos).2 (by
        simpa [g, mul_assoc, mul_left_comm, mul_comm] using hMul)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hDiv
  -- Rewrite the predecessor steplength before applying the scalar large-gradient comparison.
  rw [hRewrite]
  exact hCore

/-- Helper for Chapter11 Theorem 11.3.2: a mixed lower bound
`C * min (a * ‖g̃ₖ‖²) ‖g̃ₖ‖ ≤ f(xₖ) - f(xₖ₊₁)` on the shifted tail forces
`‖g̃ₖ‖ → 0` on the non-`atBot` branch. -/
private lemma tendsto_shiftedReducedGradientNorm_zero_of_mixedObjectiveDropLower
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (a : ℝ)
    (ha : a ∈ Set.Ioi (0 : ℝ))
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot)
    (hDropLower :
      ∃ C ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) →
          C *
              min
                (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
                (‖method.reducedGradient k‖) ≤
            method.objective (method.iterate k) - method.objective (method.iterate (k + 1))) :
    Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
  rcases objectiveTailConverges_of_notAtBot
      method hβ hε hNonterminating hObjective with
    ⟨l, hl, _hlower⟩
  rcases hDropLower with ⟨C, hCpos, hDropLower⟩
  let drop : ℕ → ℝ := fun i ↦
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
  have hDropNonneg : ∀ i, 0 ≤ drop i := by
    intro i
    dsimp [drop]
    exact sub_nonneg.mpr
      (objectiveStrictDecrease_succ method hβ hε hNonterminating i).le
  have hTailObjective :
      Tendsto (fun N : ℕ ↦ method.objective (method.iterate (N + 2))) atTop (nhds l) := by
    -- Shift the convergent tail once more to match the telescoping identity.
    refine Tendsto.congr' ?_ (hl.comp (Filter.tendsto_add_atTop_nat 1))
    exact Filter.Eventually.of_forall fun N ↦ by simp [Nat.add_assoc]
  have hDropSumsShifted :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range (N + 1)) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Telescope the shifted finite sums and pass to the limit of the tail objective values.
    have hGapTendsto :
        Tendsto
            (fun N : ℕ ↦
              method.objective (method.iterate 1) -
                method.objective (method.iterate (N + 2)))
            atTop
            (nhds (method.objective (method.iterate 1) - l)) :=
      tendsto_const_nhds.sub hTailObjective
    refine Tendsto.congr' ?_ hGapTendsto
    exact Filter.Eventually.of_forall fun N ↦ (objectiveDropSum_range_eq method N).symm
  have hDropSums :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range N) drop) atTop
        (nhds (method.objective (method.iterate 1) - l)) := by
    -- Remove the harmless one-step shift so `hasSum_iff_tendsto_nat_of_nonneg` applies directly.
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hDropSumsShifted
  have hDropSummable : Summable drop := by
    exact
      ((hasSum_iff_tendsto_nat_of_nonneg hDropNonneg
        (method.objective (method.iterate 1) - l)).2 hDropSums).summable
  let mixedTerm : ℕ → ℝ := fun i ↦
    C *
      min
        (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
        (‖method.reducedGradient (i + 1)‖)
  have hMixedTermNonneg : ∀ i, 0 ≤ mixedTerm i := by
    intro i
    dsimp [mixedTerm]
    have hMinNonneg :
        0 ≤
          min
            (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
            (‖method.reducedGradient (i + 1)‖) := by
      exact le_min
        (mul_nonneg (show 0 ≤ a from (show 0 < a from ha).le) (pow_nonneg (norm_nonneg _) _))
        (norm_nonneg _)
    exact mul_nonneg (show 0 ≤ C from (show 0 < C from hCpos).le) hMinNonneg
  have hMixedTermLe : ∀ i, mixedTerm i ≤ drop i := by
    intro i
    have hi : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hnext : method.active (i + 2) :=
      hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    simpa [mixedTerm, drop] using hDropLower (i + 1) hi hnext
  have hMixedTermSummable : Summable mixedTerm := by
    exact Summable.of_nonneg_of_le hMixedTermNonneg hMixedTermLe hDropSummable
  have hCne : C ≠ 0 := (show 0 < C from hCpos).ne'
  have hMinTermSummable :
      Summable
        (fun i ↦
          min
            (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
            (‖method.reducedGradient (i + 1)‖)) := by
    simpa [mixedTerm, mul_assoc] using
      (summable_mul_left_iff hCne).1 hMixedTermSummable
  have hMinTermTendstoZero :
      Tendsto
          (fun i ↦
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖))
          atTop
          (nhds (0 : ℝ)) := by
    exact Summable.tendsto_atTop_zero hMinTermSummable
  have hShiftedNorm :
      Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
    by_contra hNotShifted
    obtain ⟨ε, hεpos, hFreq⟩ :=
      frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero method hNotShifted
    let lowerBound : ℝ := min (a * ε ^ (2 : ℕ)) ε
    have hLowerBoundPos : 0 < lowerBound := by
      dsimp [lowerBound]
      exact lt_min (mul_pos (show 0 < a from ha) (pow_pos hεpos _)) hεpos
    have hFreqLower :
        ∃ᶠ i : ℕ in atTop,
          lowerBound ≤
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) := by
      refine hFreq.mono fun i hi ↦ ?_
      dsimp [lowerBound]
      have hSqLe :
          a * ε ^ (2 : ℕ) ≤
            a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) := by
        gcongr
        exact (show 0 ≤ a from (show 0 < a from ha).le)
      exact min_le_min hSqLe hi
    have hEventuallySmall :
        ∀ᶠ i : ℕ in atTop,
          min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) < lowerBound := by
      rw [Metric.tendsto_atTop] at hMinTermTendstoZero
      rcases hMinTermTendstoZero lowerBound hLowerBoundPos with ⟨N, hN⟩
      refine Filter.eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩
      have hNonneg :
          0 ≤
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) := by
        exact le_min
          (mul_nonneg (show 0 ≤ a from (show 0 < a from ha).le) (pow_nonneg (norm_nonneg _) _))
          (norm_nonneg _)
      simpa [Real.dist_eq, abs_of_nonneg hNonneg] using hN i hi
    have hEventuallyNotGe :
        ∀ᶠ i : ℕ in atTop,
          ¬ lowerBound ≤
            min
              (a * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
              (‖method.reducedGradient (i + 1)‖) := by
      exact hEventuallySmall.mono fun i hi hge ↦ not_le.mpr hi hge
    exact hFreqLower hEventuallyNotGe
  exact hShiftedNorm

/-- Helper for Chapter11 Theorem 11.3.2: the first Step 5 basic correction at stage `k` is one
application of `generalizedReducedGradientCorrection` to the Step 4 nonbasic trial. -/
private lemma firstCorrectionBasic_one_eq
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ) :
    generalizedReducedGradientStageTrialBasic
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1 =
      generalizedReducedGradientCorrection
        method.constraint
        (method.basicJacobian k)
        (method.iterate k).1
        (generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize
          k
          l) := by
  -- Unfold the first Step 5 update so later analytic estimates can work with the explicit
  -- corrected basic point.
  rfl

/-- Helper for Chapter11 Theorem 11.3.2: the Step 4 nonbasic trial displacement is exactly the
canonical `-αₗ • g̃ₖ` direction. -/
private lemma trialNonbasic_sub_iterate_eq_neg_trialStepSize_smul
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ) :
    generalizedReducedGradientStageTrialNonbasic
        method.iterate
        method.reducedGradient
        method.initialStepSize
        k
        l -
      (method.iterate k).2 =
        - generalizedReducedGradientTrialStepSize (method.initialStepSize k) l •
          method.reducedGradient k := by
  -- Unfold the Step 4 update once so later estimates can stay in the stable displacement spelling
  -- `-αₗ • g̃ₖ`.
  ext i
  simp [generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
    generalizedReducedGradientTrialStepSize]

/-- Helper for Chapter11 Theorem 11.3.2: the explicit first Step 5 correction exactly cancels the
frozen linearized constraint residual determined by `method.basicJacobian k`. -/
private lemma firstCorrectionLinearizedConstraint_eq_zero
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hactive : method.active k) :
    Matrix.toEuclideanLin (method.basicJacobian k).transpose
        (generalizedReducedGradientStageTrialBasic
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          (method.iterate k).1) +
      method.constraint
        ((method.iterate k).1,
          generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l) =
        0 := by
  have hBasicJacobianUnit : IsUnit (method.basicJacobian k) :=
    (Matrix.isUnit_iff_isUnit_det (method.basicJacobian k)).2
      (method.basicJacobian_nonsingular k hk hactive)
  let _ := hBasicJacobianUnit.invertible
  -- Rewrite the first Step 5 correction to the explicit Newton update before canceling the
  -- inverse-basic-Jacobian pair.
  rw [firstCorrectionBasic_one_eq]
  let cTrial : EuclideanSpace ℝ (Fin basicDim) :=
    method.constraint
      ((method.iterate k).1,
        generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize
          k
          l)
  have hCancel :
      Matrix.toEuclideanLin (method.basicJacobian k).transpose
          (Matrix.toEuclideanLin ((method.basicJacobian k)⁻¹).transpose cTrial) =
        cTrial := by
    ext i
    simp [cTrial, Matrix.toEuclideanLin_apply, ← Matrix.transpose_mul,
      Matrix.inv_mul_of_invertible]
  calc
    Matrix.toEuclideanLin (method.basicJacobian k).transpose
          (generalizedReducedGradientCorrection
              method.constraint
              (method.basicJacobian k)
              (method.iterate k).1
              (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l) -
            (method.iterate k).1) +
        method.constraint
          ((method.iterate k).1,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l) =
      - Matrix.toEuclideanLin (method.basicJacobian k).transpose
          (Matrix.toEuclideanLin ((method.basicJacobian k)⁻¹).transpose cTrial) +
        cTrial := by
          simp [cTrial, generalizedReducedGradientCorrection]
    _ = -cTrial + cTrial := by rw [hCancel]
    _ = 0 := by abel

/-- Helper for Chapter11 Theorem 11.3.2: the first Step 5 basic displacement is exactly the
inverse-basic-Jacobian correction applied to the stage-`k` trial residual. -/
private lemma firstCorrectionBasicDisplacement_eq
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ) :
    generalizedReducedGradientStageTrialBasic
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1 -
        (method.iterate k).1 =
      -Matrix.toEuclideanLin
          ((method.basicJacobian k)⁻¹).transpose
          (method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)) := by
  -- Normalize the first correction to the exact residual term that the remaining analytic
  -- estimate must control.
  rw [firstCorrectionBasic_one_eq]
  simp only [generalizedReducedGradientCorrection]
  abel_nf

/-- Helper for Chapter11 Theorem 11.3.2: the explicit Step 4 nonbasic displacement has norm
exactly `αₖ,ₗ * ‖g̃ₖ‖`. -/
private lemma trialNonbasic_sub_iterate_norm_eq_trialStepSize_mul
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    ‖generalizedReducedGradientStageTrialNonbasic
        method.iterate
        method.reducedGradient
        method.initialStepSize
        k
        l -
      (method.iterate k).2‖ =
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖ := by
  have hStepNonneg :
      0 ≤ generalizedReducedGradientTrialStepSize (method.initialStepSize k) l := by
    -- The Step 6 trial steplength is nonnegative because the continuing-stage initial
    -- steplength is positive and the dyadic divisor is positive.
    exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
  -- Rewrite the displacement to the stable `-αₖ,ₗ • g̃ₖ` form and take norms.
  rw [trialNonbasic_sub_iterate_eq_neg_trialStepSize_smul method k l]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hStepNonneg]

/-- Helper for Chapter11 Theorem 11.3.2: the norm of the first Step 5 basic displacement is the
norm of the inverse basic block acting on the Step 4 trial residual. -/
private lemma firstCorrectionBasicDisplacement_norm_eq_trialResidualAction
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ) :
    ‖generalizedReducedGradientStageTrialBasic
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1 -
      (method.iterate k).1‖ =
      ‖Matrix.toEuclideanLin
          ((method.basicJacobian k)⁻¹).transpose
          (method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l))‖ := by
  -- Rewrite the first correction into the explicit inverse-times-residual normal form before
  -- taking norms.
  rw [firstCorrectionBasicDisplacement_eq method k l]
  simp

/-- Helper for Chapter11 Theorem 11.3.2: a bound on the Step 2 inverse basic block converts the
Step 4 trial residual directly into a bound on the explicit first Step 5 basic displacement. -/
private lemma firstCorrectionBasicDisplacement_le_of_inverseBound
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ} {C : ℝ}
    (hInverse : ‖(method.basicJacobian k)⁻¹‖ ≤ C) :
    ‖generalizedReducedGradientStageTrialBasic
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1 -
      (method.iterate k).1‖ ≤
      C *
        ‖method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ := by
  let A : Matrix (Fin basicDim) (Fin basicDim) ℝ :=
    ((method.basicJacobian k)⁻¹).transpose
  let residual :
      EuclideanSpace ℝ (Fin basicDim) :=
    method.constraint
      ((method.iterate k).1,
        generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize
          k
          l)
  -- Rewrite the explicit first correction into one matrix action on the Step 4 trial residual.
  rw [firstCorrectionBasicDisplacement_norm_eq_trialResidualAction method k l]
  have hResidualColNorm :
      ‖Matrix.replicateCol (Fin 1) residual.ofLp‖ = ‖residual‖ := by
    calc
      ‖Matrix.replicateCol (Fin 1) residual.ofLp‖ = ‖WithLp.toLp 2 residual.ofLp‖ := by
        exact Matrix.frobenius_norm_replicateCol residual.ofLp
      _ = ‖residual‖ := by
        simp
  calc
    ‖Matrix.toEuclideanLin A residual‖ = ‖WithLp.toLp 2 (A.mulVec residual.ofLp)‖ := by
        rw [Matrix.toEuclideanLin_apply]
    _ = ‖Matrix.replicateCol (Fin 1) (A.mulVec residual.ofLp)‖ := by
        exact (Matrix.frobenius_norm_replicateCol (A.mulVec residual.ofLp)).symm
    _ = ‖A * Matrix.replicateCol (Fin 1) residual.ofLp‖ := by
        exact congrArg (fun M : Matrix (Fin basicDim) (Fin 1) ℝ ↦ ‖M‖)
          (Matrix.replicateCol_mulVec A residual.ofLp).symm
    _ ≤ ‖A‖ * ‖Matrix.replicateCol (Fin 1) residual.ofLp‖ := Matrix.frobenius_norm_mul A _
    _ = ‖A‖ * ‖residual‖ := by
        rw [hResidualColNorm]
    _ = ‖(method.basicJacobian k)⁻¹‖ * ‖residual‖ := by
        dsimp [A]
        rw [Matrix.frobenius_norm_transpose]
    _ ≤ C * ‖residual‖ := mul_le_mul_of_nonneg_right hInverse (norm_nonneg _)

/-- Helper for Chapter11 Theorem 11.3.2: the multiplier-weighted Step 4 residual is controlled
by the product of the multiplier norm and the residual norm. -/
private lemma firstCorrectionMultiplierResidual_le_multiplierNorm_mul
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (k l : ℕ) :
    ‖inner ℝ (method.multiplier k)
        (fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l -
              (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l))‖ ≤
      ‖method.multiplier k‖ *
        ‖fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l -
              (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ := by
  let trialResidual : EuclideanSpace ℝ (Fin basicDim) :=
    fderiv ℝ
        (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
          method.constraint ((method.iterate k).1, yN))
        (method.iterate k).2
        (generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l -
          (method.iterate k).2) -
      method.constraint
        ((method.iterate k).1,
          generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l)
  -- This is the Cauchy-Schwarz estimate for the scalar multiplier pairing.
  simpa [trialResidual, Real.norm_eq_abs, mul_comm] using
    (abs_real_inner_le_norm (method.multiplier k) trialResidual)

/-- Helper for Chapter11 Theorem 11.3.2: the Step 4 nonbasic trial residual is controlled by a
segmentwise derivative-deviation bound for the frozen-`x_B` constraint slice. -/
private lemma trialNonbasicConstraintResidual_le_of_fderivDeviation
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ} {ρ : ℝ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              ((method.iterate k).2 + t •
                (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l -
                  (method.iterate k).2)) -
            fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2‖ ≤
          ρ) :
    ‖method.constraint
          ((method.iterate k).1,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l) -
        Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l -
            (method.iterate k).2)‖ ≤
      ρ *
        ‖generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l -
          (method.iterate k).2‖ := by
  let trialN :
      EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialNonbasic
      method.iterate
      method.reducedGradient
      method.initialStepSize
      k
      l
  let F :
      EuclideanSpace ℝ (Fin nonbasicDim) →
        EuclideanSpace ℝ (Fin basicDim) :=
    fun yN ↦ method.constraint ((method.iterate k).1, yN)
  have hGateaux :
      ∀ w ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ F w (fderiv ℝ F w) := by
    intro w hw
    -- The frozen-`x_B` slice inherits the chapter remainder interface from the global `C²`
    -- constraint map.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        F
        isOpen_univ
        (((hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp
              (contDiff_prodMk_right (method.iterate k).1)).contDiffOn)
        (by simpa using hw)
  have hStepTwo :=
    (generalizedReducedGradientStepTwoSpec_iff
      method.objective
      method.constraint
      (method.iterate k)
      (method.basicJacobian k)
      (method.nonbasicJacobian k)
      (method.multiplier k)
      (method.reducedGradient k)).1 (method.stepTwoSpec k hk hactive)
  rcases hStepTwo with
    ⟨_, _, _, _, _, hNonbasicJacobian, _, _⟩
  have hIterateConstraint :
      method.constraint (method.iterate k) = 0 :=
    method.constraint_iterate_eq_zero_of_active k hk hactive
  have hSliceDeriv :
      fderiv ℝ F (method.iterate k).2 (trialN - (method.iterate k).2) =
        Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (trialN - (method.iterate k).2) := by
    -- Read the Step 2 nonbasic block as the derivative of the frozen-`x_B` slice.
    calc
      fderiv ℝ F (method.iterate k).2 (trialN - (method.iterate k).2) =
        Matrix.toEuclideanLin
          (constraintJacobianN
            (fun xB xN ↦ method.constraint (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          (trialN - (method.iterate k).2) := by
            simpa [F] using
              (constraintJacobianN_apply
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                (trialN - (method.iterate k).2)).symm
      _ =
        Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (trialN - (method.iterate k).2) := by
            rw [hNonbasicJacobian, Matrix.transpose_transpose]
  have hremainder :
      ‖F trialN - F (method.iterate k).2 -
          fderiv ℝ F (method.iterate k).2 (trialN - (method.iterate k).2)‖ ≤
        ρ * ‖trialN - (method.iterate k).2‖ := by
    -- Apply the Chapter 1 segment remainder theorem to the frozen-`x_B` slice.
    exact
      norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
        F
        (fun z ↦ fderiv ℝ F z)
        convex_univ
        hGateaux
        hbound
        (by simp)
        (by simp)
  -- Rewrite the slice remainder into the explicit Step 4 residual normal form.
  simpa [F, trialN, hIterateConstraint, hSliceDeriv] using hremainder

/-- Helper for Chapter11 Theorem 11.3.2: along the explicit first Step 5 correction, the full
constraint derivative is exactly the nonbasic Step 4 slice residual. -/
private lemma firstCorrectionConstraintFDeriv_eq_trialResidual
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hc : DifferentiableAt ℝ method.constraint (method.iterate k)) :
    fderiv ℝ method.constraint (method.iterate k)
        (generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          method.iterate k) =
      fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l -
            (method.iterate k).2) -
        method.constraint
          ((method.iterate k).1,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l) := by
  let trialN :
      EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialNonbasic
      method.iterate
      method.reducedGradient
      method.initialStepSize
      k
      l
  let basicDisp :
      EuclideanSpace ℝ (Fin basicDim) :=
    generalizedReducedGradientStageTrialBasic
      method.constraint
      method.basicJacobian
      method.reducedGradient
      method.initialStepSize
      method.iterate
      k
      l
      1 -
    (method.iterate k).1
  have hUncurryConstraint :
      Function.uncurry (fun xB xN ↦ method.constraint (xB, xN)) = method.constraint := by
    funext p
    cases p
    rfl
  have hStepTwo :=
    (generalizedReducedGradientStepTwoSpec_iff
      method.objective
      method.constraint
      (method.iterate k)
      (method.basicJacobian k)
      (method.nonbasicJacobian k)
      (method.multiplier k)
      (method.reducedGradient k)).1 (method.stepTwoSpec k hk hactive)
  rcases hStepTwo with
    ⟨_, _, _, _, hBasicJacobian, hNonbasicJacobian, _, _⟩
  have hBasicDeriv :
      fderiv ℝ
          (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
            method.constraint (yB, (method.iterate k).2))
          (method.iterate k).1
          basicDisp =
        Matrix.toEuclideanLin (method.basicJacobian k).transpose basicDisp := by
    -- Read the Step 2 basic block as the derivative of the frozen-`x_N` slice.
    calc
      fderiv ℝ
          (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
            method.constraint (yB, (method.iterate k).2))
          (method.iterate k).1
          basicDisp =
        Matrix.toEuclideanLin
          (constraintJacobianB
            (fun xB xN ↦ method.constraint (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          basicDisp := by
            simpa [basicDisp] using
              (constraintJacobianB_apply
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                basicDisp).symm
      _ = Matrix.toEuclideanLin (method.basicJacobian k).transpose basicDisp := by
            rw [hBasicJacobian, Matrix.transpose_transpose]
  have hNonbasicDeriv :
      fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) =
        Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (trialN - (method.iterate k).2) := by
    -- Read the Step 2 nonbasic block as the derivative of the frozen-`x_B` slice.
    calc
      fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) =
        Matrix.toEuclideanLin
          (constraintJacobianN
            (fun xB xN ↦ method.constraint (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          (trialN - (method.iterate k).2) := by
            simpa [trialN] using
              (constraintJacobianN_apply
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                (trialN - (method.iterate k).2)).symm
      _ =
        Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (trialN - (method.iterate k).2) := by
            rw [hNonbasicJacobian, Matrix.transpose_transpose]
  have hBasicCancel :
      Matrix.toEuclideanLin (method.basicJacobian k).transpose basicDisp =
        - method.constraint ((method.iterate k).1, trialN) := by
    -- The explicit first Step 5 correction cancels the Step 4 trial residual at the basic block.
    simpa [basicDisp, trialN] using
      eq_neg_of_add_eq_zero_left (firstCorrectionLinearizedConstraint_eq_zero method hk hactive)
  -- Expand the product derivative into the two coordinate slices and then use the exact basic
  -- cancellation from the explicit first correction.
  have hSplit :
      generalizedReducedGradientStageTrialPoint
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate
          k
          l
          1 -
        method.iterate k =
      (basicDisp, trialN - (method.iterate k).2) := by
    ext <;> simp [basicDisp, trialN, generalizedReducedGradientStageTrialPoint,
      generalizedReducedGradientTrialPoint]
  calc
    fderiv ℝ method.constraint (method.iterate k)
        (generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          method.iterate k) =
      fderiv ℝ method.constraint (method.iterate k) (basicDisp, trialN - (method.iterate k).2) := by
            rw [hSplit]
    _ =
      fderiv ℝ
          (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
            method.constraint (yB, (method.iterate k).2))
          (method.iterate k).1
          basicDisp +
        fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) := by
            simpa [hUncurryConstraint] using
              (uncurryConstraintFDeriv_apply_eq_sum
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                basicDisp
                (trialN - (method.iterate k).2)
                hc)
    _ =
      Matrix.toEuclideanLin (method.basicJacobian k).transpose basicDisp +
        fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) := by
            rw [hBasicDeriv]
    _ =
      - method.constraint ((method.iterate k).1, trialN) +
        fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) := by
            rw [hBasicCancel]
    _ =
      fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) -
        method.constraint ((method.iterate k).1, trialN) := by
            abel

/-- Helper for Chapter11 Theorem 11.3.2: along the explicit first Step 5 correction, the full
objective derivative is the expected `-αₖ,ₗ ‖g̃ₖ‖²` term plus the multiplier-weighted Step 4
constraint residual. -/
private lemma firstCorrectionObjectiveFDeriv_eq_neg_trialStepMulSq_add_trialResidual
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hf : DifferentiableAt ℝ method.objective (method.iterate k)) :
    fderiv ℝ method.objective (method.iterate k)
        (generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          method.iterate k) =
      - generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ^ (2 : ℕ) +
        inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l -
                (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1,
                generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l)) := by
  let trialN :
      EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialNonbasic
      method.iterate
      method.reducedGradient
      method.initialStepSize
      k
      l
  let basicDisp :
      EuclideanSpace ℝ (Fin basicDim) :=
    generalizedReducedGradientStageTrialBasic
      method.constraint
      method.basicJacobian
      method.reducedGradient
      method.initialStepSize
      method.iterate
      k
      l
      1 -
    (method.iterate k).1
  let α : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l
  have hUncurryObjective :
      Function.uncurry (fun xB xN ↦ method.objective (xB, xN)) = method.objective := by
    funext p
    cases p
    rfl
  have hStepTwo :=
    (generalizedReducedGradientStepTwoSpec_iff
      method.objective
      method.constraint
      (method.iterate k)
      (method.basicJacobian k)
      (method.nonbasicJacobian k)
      (method.multiplier k)
      (method.reducedGradient k)).1 (method.stepTwoSpec k hk hactive)
  rcases hStepTwo with
    ⟨_, _, _, _, _, hNonbasicJacobian, hMultiplier, hReducedGradient⟩
  have hGradN :
      partialGradientN
          (fun xB xN ↦ method.objective (xB, xN))
          (method.iterate k).1
          (method.iterate k).2 =
        method.reducedGradient k +
          Matrix.toEuclideanLin
            (method.nonbasicJacobian k)
            (method.multiplier k) := by
    exact ((eq_sub_iff_add_eq).mp hReducedGradient).symm
  have hBasicMultiplier :
      inner ℝ
          (partialGradientB
            (fun xB xN ↦ method.objective (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          basicDisp =
        inner ℝ
          (method.multiplier k)
          (Matrix.toEuclideanLin
            (method.basicJacobian k).transpose
            basicDisp) := by
    -- Move the Step 2 basic multiplier formula onto the basic displacement.
    rw [hMultiplier]
    simpa using
      (inner_toEuclideanLin_transpose_apply
        ((method.basicJacobian k).transpose)
        (method.multiplier k)
        basicDisp)
  have hNonbasicMultiplier :
      inner ℝ
          (Matrix.toEuclideanLin
            (method.nonbasicJacobian k)
            (method.multiplier k))
          (trialN - (method.iterate k).2) =
        inner ℝ
          (method.multiplier k)
          (Matrix.toEuclideanLin
            (method.nonbasicJacobian k).transpose
            (trialN - (method.iterate k).2)) := by
    -- Move the Step 2 nonbasic multiplier formula onto the nonbasic trial displacement.
    simpa using
      (inner_toEuclideanLin_transpose_apply
        ((method.nonbasicJacobian k).transpose)
        (method.multiplier k)
        (trialN - (method.iterate k).2))
  have hTrialResidual :
      Matrix.toEuclideanLin
          (method.basicJacobian k).transpose
          basicDisp =
        - method.constraint ((method.iterate k).1, trialN) := by
    -- The explicit first correction cancels the Step 4 trial residual in the basic block.
    simpa [basicDisp, trialN] using
      eq_neg_of_add_eq_zero_left (firstCorrectionLinearizedConstraint_eq_zero method hk hactive)
  have hNonbasicDeriv :
      Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (trialN - (method.iterate k).2) =
        fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) := by
    -- Read the Step 2 nonbasic block as the derivative of the frozen-`x_B` constraint slice.
    calc
      Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (trialN - (method.iterate k).2) =
        Matrix.toEuclideanLin
          (constraintJacobianN
            (fun xB xN ↦ method.constraint (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          (trialN - (method.iterate k).2) := by
            rw [hNonbasicJacobian, Matrix.transpose_transpose]
      _ =
        fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (trialN - (method.iterate k).2) := by
            simpa using
              (constraintJacobianN_apply
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                (trialN - (method.iterate k).2))
  have hReducedGradientTerm :
      inner ℝ (method.reducedGradient k) (trialN - (method.iterate k).2) =
        - α * ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
    -- The Step 4 displacement is exactly `-αₖ,ₗ • g̃ₖ`, so its objective contribution is the
    -- expected negative quadratic term.
    rw [trialNonbasic_sub_iterate_eq_neg_trialStepSize_smul method k l]
    rw [neg_smul, inner_neg_right, inner_smul_right]
    simpa [α, real_inner_self_eq_norm_sq]
  have hSplit :
      generalizedReducedGradientStageTrialPoint
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate
          k
          l
          1 -
        method.iterate k =
      (basicDisp, trialN - (method.iterate k).2) := by
    ext <;> simp [basicDisp, trialN, generalizedReducedGradientStageTrialPoint,
      generalizedReducedGradientTrialPoint]
  -- Expand the full derivative into the two coordinate slices, isolate the negative
  -- `αₖ,ₗ ‖g̃ₖ‖²` contribution, and leave the remaining multiplier term as the exact trial
  -- residual that still needs quantitative control.
  calc
    fderiv ℝ method.objective (method.iterate k)
        (generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          method.iterate k) =
      fderiv ℝ method.objective (method.iterate k) (basicDisp, trialN - (method.iterate k).2) := by
            rw [hSplit]
    _ =
      inner ℝ
          (partialGradientB
            (fun xB xN ↦ method.objective (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          basicDisp +
        inner ℝ
          (partialGradientN
            (fun xB xN ↦ method.objective (xB, xN))
          (method.iterate k).1
          (method.iterate k).2)
          (trialN - (method.iterate k).2) := by
            simpa [hUncurryObjective] using
              (uncurryFDeriv_apply_eq_inner_partialGradients
                (fun xB xN ↦ method.objective (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                basicDisp
                (trialN - (method.iterate k).2)
                hf)
    _ =
      inner ℝ
          (method.multiplier k)
          (Matrix.toEuclideanLin
            (method.basicJacobian k).transpose
            basicDisp) +
        inner ℝ
          (partialGradientN
            (fun xB xN ↦ method.objective (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          (trialN - (method.iterate k).2) := by
            rw [hBasicMultiplier]
    _ =
      inner ℝ
          (method.multiplier k)
          (Matrix.toEuclideanLin
            (method.basicJacobian k).transpose
            basicDisp) +
        (inner ℝ (method.reducedGradient k) (trialN - (method.iterate k).2) +
          inner ℝ
            (Matrix.toEuclideanLin
              (method.nonbasicJacobian k)
              (method.multiplier k))
            (trialN - (method.iterate k).2)) := by
            rw [hGradN, inner_add_left]
    _ =
      inner ℝ
          (method.multiplier k)
          (Matrix.toEuclideanLin
            (method.basicJacobian k).transpose
            basicDisp) +
        (inner ℝ (method.reducedGradient k) (trialN - (method.iterate k).2) +
          inner ℝ
            (method.multiplier k)
            (Matrix.toEuclideanLin
              (method.nonbasicJacobian k).transpose
              (trialN - (method.iterate k).2))) := by
            rw [hNonbasicMultiplier]
    _ =
      inner ℝ
          (method.multiplier k)
          (- method.constraint ((method.iterate k).1, trialN)) +
        (inner ℝ (method.reducedGradient k) (trialN - (method.iterate k).2) +
          inner ℝ
            (method.multiplier k)
            (Matrix.toEuclideanLin
              (method.nonbasicJacobian k).transpose
              (trialN - (method.iterate k).2))) := by
            rw [hTrialResidual]
    _ =
      - α * ‖method.reducedGradient k‖ ^ (2 : ℕ) +
        inner ℝ (method.multiplier k)
          (Matrix.toEuclideanLin
              (method.nonbasicJacobian k).transpose
              (trialN - (method.iterate k).2) -
            method.constraint ((method.iterate k).1, trialN)) := by
            rw [hReducedGradientTerm]
            calc
              inner ℝ (method.multiplier k) (-method.constraint ((method.iterate k).1, trialN)) +
                  (-α * ‖method.reducedGradient k‖ ^ (2 : ℕ) +
                    inner ℝ (method.multiplier k)
                      ((Matrix.toEuclideanLin
                          (method.nonbasicJacobian k).transpose)
                        (trialN - (method.iterate k).2))) =
                -α * ‖method.reducedGradient k‖ ^ (2 : ℕ) +
                  (inner ℝ (method.multiplier k) (-method.constraint ((method.iterate k).1, trialN)) +
                    inner ℝ (method.multiplier k)
                      ((Matrix.toEuclideanLin
                          (method.nonbasicJacobian k).transpose)
                        (trialN - (method.iterate k).2))) := by
                    ring
              _ =
                -α * ‖method.reducedGradient k‖ ^ (2 : ℕ) +
                  inner ℝ (method.multiplier k)
                    (-method.constraint ((method.iterate k).1, trialN) +
                      (Matrix.toEuclideanLin
                        (method.nonbasicJacobian k).transpose)
                        (trialN - (method.iterate k).2)) := by
                    rw [← inner_add_right]
              _ =
                -α * ‖method.reducedGradient k‖ ^ (2 : ℕ) +
                  inner ℝ (method.multiplier k)
                    ((Matrix.toEuclideanLin
                        (method.nonbasicJacobian k).transpose)
                        (trialN - (method.iterate k).2) -
                      method.constraint ((method.iterate k).1, trialN)) := by
                    simp [sub_eq_add_neg, add_comm, add_left_comm]
    _ =
      - generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ^ (2 : ℕ) +
        inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (trialN - (method.iterate k).2) -
            method.constraint ((method.iterate k).1, trialN)) := by
            simpa [α] using congrArg
              (fun z ↦
                - α * ‖method.reducedGradient k‖ ^ (2 : ℕ) +
                  inner ℝ (method.multiplier k)
                    (z - method.constraint ((method.iterate k).1, trialN)))
              hNonbasicDeriv

/-- Helper for Chapter11 Theorem 11.3.2: a full-space constraint remainder bound together with a
bound on the Step 4 nonbasic trial residual controls the explicit first Step 5 constraint norm. -/
private lemma firstCorrectionConstraintNorm_le_of_fderivDeviation_and_trialResidual
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ} {ρ R : ℝ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ
              method.constraint
              (method.iterate k + t •
                (generalizedReducedGradientStageTrialPoint
                    method.constraint
                    method.basicJacobian
                    method.reducedGradient
                    method.initialStepSize
                    method.iterate
                    k
                    l
                    1 -
                  method.iterate k)) -
            fderiv ℝ method.constraint (method.iterate k)‖ ≤
          ρ)
    (hTrialResidual :
      ‖fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l -
              (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ ≤
        R) :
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
      ρ *
          ‖generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1 -
            method.iterate k‖ +
        R := by
  let trialPoint :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialPoint
      method.constraint
      method.basicJacobian
      method.reducedGradient
      method.initialStepSize
      method.iterate
      k
      l
      1
  let d :=
    trialPoint - method.iterate k
  have hcAll : Differentiable ℝ method.constraint :=
    (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable (by norm_num)
  have hc : DifferentiableAt ℝ method.constraint (method.iterate k) := hcAll (method.iterate k)
  have hGateaux :
      ∀ w ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.constraint w
        (fderiv ℝ method.constraint w) := by
    intro w hw
    -- The full constraint map itself satisfies the chapter Gateaux interface on `Set.univ`.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        method.constraint
        isOpen_univ
        (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffOn
        (by simpa using hw)
  have hremainder :
      ‖method.constraint trialPoint - method.constraint (method.iterate k) -
          fderiv ℝ method.constraint (method.iterate k) d‖ ≤
        ρ * ‖d‖ := by
    -- Apply the Chapter 1 segment remainder theorem on the full product space.
    exact
      norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
        method.constraint
        (fun z ↦ fderiv ℝ method.constraint z)
        convex_univ
        hGateaux
        hbound
        (by simp [trialPoint])
        (by simp)
  have hIterateConstraint :
      method.constraint (method.iterate k) = 0 :=
    method.constraint_iterate_eq_zero_of_active k hk hactive
  have hLinearPart :
      fderiv ℝ method.constraint (method.iterate k) d =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l -
              (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l) :=
    firstCorrectionConstraintFDeriv_eq_trialResidual method hk hactive hc
  -- Split the corrected-point residual into the full-space Taylor remainder and the remaining
  -- Step 4 slice residual.
  calc
    ‖method.constraint trialPoint‖ =
      ‖(method.constraint trialPoint - method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k) d) +
          fderiv ℝ method.constraint (method.iterate k) d‖ := by
            rw [hIterateConstraint]
            abel
    _ ≤
      ‖method.constraint trialPoint - method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k) d‖ +
        ‖fderiv ℝ method.constraint (method.iterate k) d‖ := by
          exact norm_add_le _ _
    _ ≤
      ρ * ‖d‖ +
        ‖fderiv ℝ method.constraint (method.iterate k) d‖ := by
          gcongr
    _ ≤ ρ * ‖d‖ + R := by
          rw [hLinearPart]
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hTrialResidual (ρ * ‖d‖)

/-- Helper for Chapter11 Theorem 11.3.2: the owner-level threshold bridge only needs a
small-product condition that makes the modified Step 6/Step 7 search accept some correction.
This keeps the frontier at the actual search interface instead of the stale monolithic
`j = 1` conjunction. -/
private lemma residualAccepts_of_firstCorrectionConstraintQuadraticBound
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {K : ℝ}
    (hK : K ∈ Set.Ioi (0 : ℝ))
    (hBound :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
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
          K *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖)^2) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          η →
        generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            k
            l
            1 := by
  let η : ℝ := min 1 (method.εBar / K)
  refine ⟨η, by
    -- Choose a positive radius controlled simultaneously by `1` and `εBar / K`.
    dsimp [η]
    exact lt_min zero_lt_one (div_pos method.epsilonBar_pos hK), ?_⟩
  intro k l hk hnext hSmall
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  have hτnonneg : 0 ≤ τ := by
    -- The trial-step product is nonnegative on every continuing stage.
    dsimp [τ]
    exact mul_nonneg
      (div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _))
      (norm_nonneg _)
  have hτsq_le_η : τ ^ (2 : Nat) ≤ η := by
    have hη_le_one : η ≤ 1 := min_le_left _ _
    have hτ_le_one : τ ≤ 1 := le_trans hSmall hη_le_one
    nlinarith
  have hKη_le_eps : K * η ≤ method.εBar := by
    have hη_le_ratio : η ≤ method.εBar / K := min_le_right _ _
    have hKη_le_ratio : K * η ≤ K * (method.εBar / K) := by
      exact mul_le_mul_of_nonneg_left hη_le_ratio hK.le
    calc
      K * η ≤ K * (method.εBar / K) := hKη_le_ratio
      _ = method.εBar := by
        calc
          K * (method.εBar / K) = (K / K) * method.εBar := by ring
          _ = 1 * method.εBar := by rw [div_self (ne_of_gt hK)]
          _ = method.εBar := by ring
  have hKτsq_le_eps : K * τ ^ (2 : Nat) ≤ method.εBar := by
    have hKτsq_le_Kη : K * τ ^ (2 : Nat) ≤ K * η := by
      exact mul_le_mul_of_nonneg_left hτsq_le_η hK.le
    exact le_trans hKτsq_le_Kη hKη_le_eps
  have hConstraintBound := hBound k l hk hnext
  -- Read the quantitative norm estimate as the public Step 5 residual-acceptance predicate.
  simpa [generalizedReducedGradientResidualAccepts,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint, τ] using
    le_trans hConstraintBound hKτsq_le_eps

/-- Helper for Chapter11 Theorem 11.3.2: once the explicit first Step 5 basic displacement is
linear in `τ = αₖ,ₗ * ‖g̃ₖ‖`, the full public trial-point displacement is also linear in `τ`. -/
private lemma firstCorrectionDisplacement_le_of_basicDisplacementLinearBound
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {B : ℝ}
    (_hB : B ∈ Set.Ioi (0 : ℝ))
    (hBasicDisp :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖generalizedReducedGradientStageTrialBasic
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          (method.iterate k).1‖ ≤
          B *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖)) :
    ∃ M ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          method.iterate k‖ ≤
          M *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) := by
  let M : ℝ := max B 1
  refine ⟨M, by
    -- Keep one positive displacement constant that dominates both the basic and nonbasic pieces.
    dsimp [M]
    have hOne : (0 : ℝ) < 1 := by norm_num
    exact lt_of_lt_of_le hOne (le_max_right _ _), ?_⟩
  intro k l hk hnext
  let trialPoint :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialPoint
      method.constraint
      method.basicJacobian
      method.reducedGradient
      method.initialStepSize
      method.iterate
      k
      l
      1
  let trialN :
      EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialNonbasic
      method.iterate
      method.reducedGradient
      method.initialStepSize
      k
      l
  let basicDisp :
      EuclideanSpace ℝ (Fin basicDim) :=
    generalizedReducedGradientStageTrialBasic
      method.constraint
      method.basicJacobian
      method.reducedGradient
      method.initialStepSize
      method.iterate
      k
      l
      1 -
    (method.iterate k).1
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  have hτnonneg : 0 ≤ τ := by
    -- The public small parameter is a nonnegative product of the trial step and the norm.
    dsimp [τ]
    exact mul_nonneg
      (div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _))
      (norm_nonneg _)
  have hNonbasicDisp :
      ‖trialN - (method.iterate k).2‖ ≤ 1 * τ := by
    -- The nonbasic Step 4 displacement is exactly `τ`.
    simpa [trialN, τ, one_mul] using
      (trialNonbasic_sub_iterate_norm_eq_trialStepSize_mul method hk hnext).le
  have hSplit :
      trialPoint - method.iterate k = (basicDisp, trialN - (method.iterate k).2) := by
    -- Split the public trial-point displacement into its basic and nonbasic coordinates.
    ext <;> simp [trialPoint, basicDisp, trialN, generalizedReducedGradientStageTrialPoint,
      generalizedReducedGradientTrialPoint]
  -- Compare both coordinate norms against the common displacement constant `M`.
  rw [hSplit, Prod.norm_def]
  apply max_le
  · exact le_trans (by simpa [basicDisp, τ] using hBasicDisp k l hk hnext) <|
      by
        dsimp [M]
        simpa using mul_le_mul_of_nonneg_right (le_max_left B 1) hτnonneg
  · exact le_trans hNonbasicDisp <|
      by
        dsimp [M]
        simpa using mul_le_mul_of_nonneg_right (le_max_right B 1) hτnonneg

/-- Helper for Chapter11 Theorem 11.3.2: once the Step 4 trial residual is linearly controlled
in `τ = αₖ,ₗ * ‖g̃ₖ‖`, the uniform inverse-block bound upgrades that control to the full explicit
first-correction displacement. -/
private lemma
    firstCorrectionDisplacementLinearModel_of_inverseBound_and_trialResidualLinearBound
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {CAB CResidual : ℝ}
    (hCABnonneg : 0 ≤ CAB)
    (hInverse :
      ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.basicJacobian k)⁻¹‖ ≤ CAB)
    (hResidual :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ ≤
          CResidual *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖)) :
    ∃ M ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 -
          method.iterate k‖ ≤
          M *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) := by
  let B : ℝ := max (CAB * CResidual) 1
  have hB : B ∈ Set.Ioi (0 : ℝ) := by
    -- Keep one positive basic-displacement constant that dominates the inverse-times-residual
    -- estimate and the degenerate zero case.
    dsimp [B]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
  refine
    firstCorrectionDisplacement_le_of_basicDisplacementLinearBound
      method
      hB
      ?_
  intro k l hk hnext
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  have hτnonneg : 0 ≤ τ := by
    -- The public small parameter is a nonnegative product on every continuing stage.
    dsimp [τ]
    exact mul_nonneg
      (div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _))
      (norm_nonneg _)
  have hactive : method.active k := by
    -- Any continuing stage `k + 1` comes from an active stage `k` in the owner Step 3 rule.
    have hContinue :
        method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
      have hActiveSucc :
          (1 ≤ k → method.active (k + 1)) ↔
            method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
        simpa using method.active_succ_iff k
      exact hActiveSucc.mp (fun _ ↦ hnext)
    exact hContinue.1
  -- First convert the trial residual into a basic-displacement bound, then package it with the
  -- already-proved full-space displacement wrapper.
  calc
    ‖generalizedReducedGradientStageTrialBasic
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate
          k
          l
          1 -
        (method.iterate k).1‖ ≤
      CAB *
        ‖method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ := by
          exact
            firstCorrectionBasicDisplacement_le_of_inverseBound
              method
              (hInverse k hk hnext)
    _ ≤ CAB * (CResidual * τ) := by
          exact mul_le_mul_of_nonneg_left (hResidual k l hk hnext) hCABnonneg
    _ = (CAB * CResidual) * τ := by ring
    _ ≤ B * τ := by
          dsimp [B]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hτnonneg

/-- Helper for Chapter11 Theorem 11.3.2: on any tail where `δ ≤ ‖g̃ₖ‖`, a small product bound
`αₖ,ₗ * ‖g̃ₖ‖ ≤ η` forces the absolute Step 6 trial steplength bound `αₖ,ₗ ≤ η / δ`. -/
private lemma trialStepSize_le_div_of_stepMulNorm_le_of_reducedGradientNorm_ge
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ} {δ η : ℝ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hδpos : 0 < δ)
    (hGradLower : δ ≤ ‖method.reducedGradient k‖)
    (hStepMul :
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ≤
        η) :
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤ η / δ := by
  let α : ℝ := generalizedReducedGradientTrialStepSize (method.initialStepSize k) l
  let g : ℝ := ‖method.reducedGradient k‖
  have hAlphaNonneg : 0 ≤ α := by
    -- Continuing stages keep the dyadically scaled Step 6 trial steplength nonnegative.
    dsimp [α]
    exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
  have hAlphaScaled :
      α * δ ≤ α * g := by
    -- Multiply the large-gradient lower bound by the nonnegative trial steplength.
    exact mul_le_mul_of_nonneg_left hGradLower hAlphaNonneg
  have hAlphaDeltaLe :
      α * δ ≤ η := by
    -- Compare `α * δ` to the assumed small product `α * ‖g̃ₖ‖`.
    exact le_trans hAlphaScaled (by simpa [α, g] using hStepMul)
  -- Divide by the positive lower bound `δ` to recover the absolute trial-steplength estimate.
  exact (le_div_iff₀ hδpos).2 (by simpa [α, mul_comm, mul_left_comm, mul_assoc] using hAlphaDeltaLe)

/-- Helper for Chapter11 Theorem 11.3.2: a full-space objective Taylor remainder bound together
with direct control of the multiplier-weighted Step 4 trial residual gives the desired
first-order-plus-error upper model at the explicit first correction. -/
private lemma firstCorrectionObjectiveUpper_le_of_fderivDeviation_and_trialResidual
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {k l : ℕ} {ρ R : ℝ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ
              method.objective
              (method.iterate k + t •
                (generalizedReducedGradientStageTrialPoint
                    method.constraint
                    method.basicJacobian
                    method.reducedGradient
                    method.initialStepSize
                    method.iterate
                    k
                    l
                    1 -
                  method.iterate k)) -
            fderiv ℝ method.objective (method.iterate k)‖ ≤
          ρ)
    (hTrialResidual :
      ‖inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l -
                (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1,
                generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l))‖ ≤
        R) :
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
        ρ *
          ‖generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1 -
            method.iterate k‖ +
        R := by
  let trialPoint :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    generalizedReducedGradientStageTrialPoint
      method.constraint
      method.basicJacobian
      method.reducedGradient
      method.initialStepSize
      method.iterate
      k
      l
      1
  let d := trialPoint - method.iterate k
  have hfAll : Differentiable ℝ method.objective :=
    (hC2f.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable (by norm_num)
  have hf : DifferentiableAt ℝ method.objective (method.iterate k) := hfAll (method.iterate k)
  have hGateaux :
      ∀ w ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.objective w
        (fderiv ℝ method.objective w) := by
    intro w hw
    -- The full objective map satisfies the chapter Gateaux interface on `Set.univ`.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        method.objective
        isOpen_univ
        (hC2f.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffOn
        (by simpa using hw)
  have hremainder :
      ‖method.objective trialPoint - method.objective (method.iterate k) -
          fderiv ℝ method.objective (method.iterate k) d‖ ≤
        ρ * ‖d‖ := by
    -- Apply the Chapter 1 segment remainder theorem to the full objective on the product space.
    exact
      norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
        method.objective
        (fun z ↦ fderiv ℝ method.objective z)
        convex_univ
        hGateaux
        hbound
        (by simp [trialPoint])
        (by simp)
  have hRemainderLe :
      method.objective trialPoint - method.objective (method.iterate k) -
          fderiv ℝ method.objective (method.iterate k) d ≤
        ρ * ‖d‖ := by
    -- On the real line, the norm remainder bound gives the upper scalar remainder estimate.
    exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hremainder)).2
  have hLinearPart :
      fderiv ℝ method.objective (method.iterate k) d =
        - generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : Nat) +
          inner ℝ (method.multiplier k)
            (fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l -
                  (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1,
                  generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l)) :=
    firstCorrectionObjectiveFDeriv_eq_neg_trialStepMulSq_add_trialResidual method hk hactive hf
  have hResidualLe :
      inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l -
                (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1,
                generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l)) ≤
        R := by
    -- The scalar multiplier-residual contribution is dominated by its norm bound.
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hTrialResidual)
  -- Combine the scalar Taylor remainder with the exact derivative identity for the explicit
  -- first correction.
  calc
    method.objective trialPoint ≤
        method.objective (method.iterate k) +
          fderiv ℝ method.objective (method.iterate k) d +
          ρ * ‖d‖ := by
            linarith
    _ ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : Nat) +
          R +
          ρ * ‖d‖ := by
            rw [hLinearPart]
            linarith
    _ =
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : Nat) +
          ρ * ‖(trialPoint - method.iterate k)‖ +
          R := by
            simp [d]
            ring

/-- Helper for Chapter11 Theorem 11.3.2: an explicit first-order-plus-quadratic objective upper
model yields the modified Step 7 sufficient-decrease test once the trial steplength itself is
uniformly small. -/
private lemma firstCorrectionSufficientDecrease_of_upperModel_and_stepSize_le
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {K : ℝ}
    (hK : K ∈ Set.Ioi (0 : ℝ))
    (hUpper :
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
            K *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖)^2) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          η →
        generalizedReducedGradientSufficientDecreaseAccepts
            method.objective
            method.iterate
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            method.reducedGradient
            method.initialStepSize
            β
            k
            l
            1 := by
  let η : ℝ := (1 - β / 2) / K
  have hMarginPos : 0 < 1 - β / 2 := by
    nlinarith [hβ.2]
  refine ⟨η, by
    -- Make the quadratic objective remainder absorbable into the linear term.
    dsimp [η]
    exact div_pos hMarginPos hK, ?_⟩
  intro k l hk hnext hAlphaSmall
  let α : ℝ := generalizedReducedGradientTrialStepSize (method.initialStepSize k) l
  let g : ℝ := ‖method.reducedGradient k‖
  have hAlphaNonneg : 0 ≤ α := by
    -- Every continuing-stage trial steplength is nonnegative.
    dsimp [α]
    exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
  have hCoeff : K * α ≤ 1 - β / 2 := by
    -- The absolute step bound is exactly what converts the quadratic remainder to the linear
    -- sufficient-decrease margin.
    have hKmul : K * α ≤ K * η := by
      exact mul_le_mul_of_nonneg_left hAlphaSmall hK.le
    calc
      K * α ≤ K * η := hKmul
      _ = 1 - β / 2 := by
        calc
          K * η = (K / K) * (1 - β / 2) := by
            dsimp [η]
            ring
          _ = 1 * (1 - β / 2) := by rw [div_self (ne_of_gt hK)]
          _ = 1 - β / 2 := by ring
  have hScaleNonneg : 0 ≤ α * g ^ (2 : Nat) := by
    positivity
  have hRemainderLe :
      K * (α * g)^2 ≤ (1 - β / 2) * (α * g ^ (2 : Nat)) := by
    calc
      K * (α * g)^2 = (K * α) * (α * g ^ (2 : Nat)) := by ring
      _ ≤ (1 - β / 2) * (α * g ^ (2 : Nat)) := by
        gcongr
  have hUpper' := hUpper k l hk hnext
  have hFinal :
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
          (α * β * g ^ (2 : Nat)) / 2 := by
    -- After the scalar absorption, the public sufficient-decrease inequality is immediate.
    calc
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
        method.objective (method.iterate k) - α * g ^ (2 : Nat) +
          K * (α * g)^2 := hUpper'
      _ ≤ method.objective (method.iterate k) - α * g ^ (2 : Nat) +
          (1 - β / 2) * (α * g ^ (2 : Nat)) := by
            linarith [hRemainderLe]
      _ = method.objective (method.iterate k) -
          (α * β * g ^ (2 : Nat)) / 2 := by ring
  simpa [generalizedReducedGradientSufficientDecreaseAccepts,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint, α, g] using
    hFinal

/-- Helper for Chapter11 Theorem 11.3.2: once the explicit first-correction objective upper
model gives a uniform absolute Step 6 steplength threshold, the large-gradient lower bound
`δ ≤ ‖g̃ₖ‖` converts it into a uniform threshold in the product `αₖ,ₗ * ‖g̃ₖ‖`. -/
private lemma
    firstCorrectionSufficientDecrease_of_trialStepMulNorm_le_threshold_of_upperModel_and_reducedGradientNorm_ge
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {δ K : ℝ}
    (hδpos : 0 < δ)
    (hK : K ∈ Set.Ioi (0 : ℝ))
    (hUpper :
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
            K *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖)^2) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        δ ≤ ‖method.reducedGradient k‖ →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          η →
        generalizedReducedGradientSufficientDecreaseAccepts
            method.objective
            method.iterate
            (generalizedReducedGradientStageTrialBasic
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate)
            (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize)
            method.reducedGradient
            method.initialStepSize
            β
            k
            l
            1 := by
  rcases
      firstCorrectionSufficientDecrease_of_upperModel_and_stepSize_le
        method
        hβ
        hK
        hUpper with
    ⟨ηStep, hηStepPos, hStep⟩
  refine ⟨ηStep * δ, mul_pos hηStepPos hδpos, ?_⟩
  intro k l hk hnext hGradLower hStepMul
  have hAlphaSmall :
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤ ηStep := by
    have hAlphaLe :
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          (ηStep * δ) / δ :=
      trialStepSize_le_div_of_stepMulNorm_le_of_reducedGradientNorm_ge
        method
        hk
        hnext
        hδpos
        hGradLower
        hStepMul
    -- Use the large-gradient lower bound only once to turn the product threshold into the
    -- absolute Step 6 steplength threshold consumed by the public Step 7 helper.
    calc
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          (ηStep * δ) / δ := hAlphaLe
      _ = ηStep := by
          rw [mul_div_assoc, div_self (ne_of_gt hδpos), mul_one]
  -- The remaining sufficient-decrease step is exactly the owner-level absolute-threshold helper.
  exact hStep k l hk hnext hAlphaSmall

/-- Helper for Chapter11 Theorem 11.3.2: separate residual and sufficient-decrease thresholds
for the explicit first Step 5 correction assemble to an owner-level accepted-correction
witness at the same backtracking depth. -/
private lemma
    acceptedCorrection_exists_of_residualThreshold_and_sufficientDecreaseThreshold
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    {δ : ℝ}
    (hResidualThreshold :
      ∃ ηResidual ∈ Set.Ioi (0 : ℝ),
        ∀ k l, 1 ≤ k → method.active (k + 1) →
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ≤
            ηResidual →
          generalizedReducedGradientResidualAccepts
              method.constraint
              method.εBar
              (generalizedReducedGradientStageTrialBasic
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                method.iterate)
              (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize)
              k
              l
              1)
    (hDecreaseThreshold :
      ∃ ηDecrease ∈ Set.Ioi (0 : ℝ),
        ∀ k l, 1 ≤ k → method.active (k + 1) →
          δ ≤ ‖method.reducedGradient k‖ →
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ≤
            ηDecrease →
          generalizedReducedGradientSufficientDecreaseAccepts
              method.objective
              method.iterate
              (generalizedReducedGradientStageTrialBasic
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                method.iterate)
              (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize)
              method.reducedGradient
              method.initialStepSize
              β
              k
              l
              1) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        δ ≤ ‖method.reducedGradient k‖ →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          η →
        ∃ j,
          generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
              method.objective
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              β
              method.εBar
              method.maxCorrections
              method.iterate
              k
              l =
            some j := by
  rcases hResidualThreshold with ⟨ηResidual, hηResidualPos, hResidual⟩
  rcases hDecreaseThreshold with ⟨ηDecrease, hηDecreasePos, hDecrease⟩
  refine ⟨min ηResidual ηDecrease, by
    exact lt_min
      (show 0 < ηResidual from hηResidualPos)
      (show 0 < ηDecrease from hηDecreasePos), ?_⟩
  intro k l hk hnext hGradLower hSmall
  have hResidualSmall :
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ≤
        ηResidual :=
    le_trans hSmall (min_le_left _ _)
  have hDecreaseSmall :
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ≤
        ηDecrease :=
    le_trans hSmall (min_le_right _ _)
  have hResidualAccepts :
      generalizedReducedGradientResidualAccepts
          method.constraint
          method.εBar
          (generalizedReducedGradientStageTrialBasic
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate)
          (generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize)
          k
          l
          1 :=
    hResidual k l hk hnext hResidualSmall
  have hSufficientDecrease :
      generalizedReducedGradientSufficientDecreaseAccepts
          method.objective
          method.iterate
          (generalizedReducedGradientStageTrialBasic
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate)
          (generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize)
          method.reducedGradient
          method.initialStepSize
          β
          k
          l
          1 :=
    hDecrease k l hk hnext hGradLower hDecreaseSmall
  -- Feed the explicit `j = 1` residual and Step 7 witnesses into the already-proved owner-level
  -- search wrapper.
  exact
    acceptedCorrection_exists_of_step5_one_and_sufficientDecrease
      method
      k
      l
      hResidualAccepts
      hSufficientDecrease

/-- Helper for Chapter11 Theorem 11.3.2: once the explicit first correction satisfies both the
quadratic residual model and the quadratic objective upper model, the owner-level modified
Step 6/Step 7 search has a uniform large-gradient acceptance threshold. -/
private lemma acceptedCorrection_exists_of_firstCorrectionModels
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {δ KConstraint KObjective : ℝ}
    (hδpos : 0 < δ)
    (hKConstraint : KConstraint ∈ Set.Ioi (0 : ℝ))
    (hConstraintBound :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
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
              ‖method.reducedGradient k‖)^2)
    (hKObjective : KObjective ∈ Set.Ioi (0 : ℝ))
    (hObjectiveUpper :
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
                ‖method.reducedGradient k‖)^2) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        δ ≤ ‖method.reducedGradient k‖ →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          η →
        ∃ j,
          generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
              method.objective
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              β
              method.εBar
              method.maxCorrections
              method.iterate
              k
              l =
            some j := by
  -- Split the owner-level bridge into the public Step 5 threshold and the large-gradient Step 7
  -- threshold, then intersect those radii.
  exact
    acceptedCorrection_exists_of_residualThreshold_and_sufficientDecreaseThreshold
      method
      (residualAccepts_of_firstCorrectionConstraintQuadraticBound
        method
        hKConstraint
        hConstraintBound)
      (
        firstCorrectionSufficientDecrease_of_trialStepMulNorm_le_threshold_of_upperModel_and_reducedGradientNorm_ge
          method
          hβ
          hδpos
          hKObjective
          hObjectiveUpper
      )

/-- Helper for Chapter11 Theorem 11.3.2: inside the compact first-correction tube, the frozen
Step 4 nonbasic residual is quadratically small in
`τ = αₖ,ₗ * ‖g̃ₖ‖`. -/
private lemma trialNonbasicConstraintResidualQuadratic_of_tailControlData
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hC2c : ContDiff ℝ 2 method.constraint)
    {tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))}
    {tubeBallRadius LConstraint : ℝ}
    (hTubeSubsetBall :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius)
    (hTubeSegment :
      ∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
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
          tube)
    (hLConstraintNonneg : 0 ≤ LConstraint)
    (hLConstraintBound :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.constraint) z‖ ≤ LConstraint)
    (hConstraintGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.constraint z
        (fderiv ℝ method.constraint z))
    (hConstraintFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.constraint) z
        (fderiv ℝ (fderiv ℝ method.constraint) z))
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    ‖fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l -
            (method.iterate k).2) -
        method.constraint
          ((method.iterate k).1,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l)‖ ≤
      LConstraint *
        (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
  let p :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    ((method.iterate k).1,
      generalizedReducedGradientStageTrialNonbasic
        method.iterate
        method.reducedGradient
        method.initialStepSize
        k
        l)
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  have hactive : method.active k := by
    -- Any continuing stage `k + 1` comes from an active stage `k`.
    have hContinue :
        method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
      have hActiveSucc :
          (1 ≤ k → method.active (k + 1)) ↔
            method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
        simpa using method.active_succ_iff k
      exact hActiveSucc.mp (fun _ ↦ hnext)
    exact hContinue.1
  have hIterateBall :
      method.iterate k ∈ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius := by
    have hIterateInTube : method.iterate k ∈ tube := by
      simpa using hTubeSegment k l 0 hk hnext (by simp)
    exact hTubeSubsetBall hIterateInTube
  have hIterateNorm :
      ‖(method.iterate k).1‖ ≤ tubeBallRadius := by
    have hNorm :
        ‖method.iterate k‖ ≤ tubeBallRadius := by
      simpa [Metric.mem_closedBall] using hIterateBall
    exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).1
  have hTrialPointBall :
      generalizedReducedGradientStageTrialPoint
          method.constraint
          method.basicJacobian
          method.reducedGradient
          method.initialStepSize
          method.iterate
          k
          l
          1 ∈
        Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius := by
    have hTrialPointInTube :
        generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 ∈
          tube := by
      simpa using hTubeSegment k l 1 hk hnext (by simp)
    exact hTubeSubsetBall hTrialPointInTube
  have hTrialNonbasicNorm :
      ‖generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize
          k
          l‖ ≤ tubeBallRadius := by
    have hTrialPointSecondNorm :
        ‖(generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1).2‖ ≤
          tubeBallRadius := by
      have hNorm :
          ‖generalizedReducedGradientStageTrialPoint
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                method.iterate
                k
                l
                1‖ ≤
            tubeBallRadius := by
        simpa [Metric.mem_closedBall] using hTrialPointBall
      exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).2
    have hTrialNonbasicEq :
        (generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1).2 =
          generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l := by
      simp [generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint]
    exact hTrialNonbasicEq ▸ hTrialPointSecondNorm
  have hpBall :
      p ∈ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius := by
    have hNorm : ‖p‖ ≤ tubeBallRadius := by
      dsimp [p]
      simpa [Prod.norm_def] using max_le hIterateNorm hTrialNonbasicNorm
    simpa [Metric.mem_closedBall] using hNorm
  have hSliceDeviationBound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ method.constraint
              (method.iterate k + t • (p - method.iterate k)) -
            fderiv ℝ method.constraint (method.iterate k)‖ ≤
          LConstraint * ‖p - method.iterate k‖ := by
    intro t ht
    let z := method.iterate k + t • (p - method.iterate k)
    have hzBall :
        z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius := by
      -- The frozen Step 4 slice segment stays inside the same closed ball.
      simpa [z, p, AffineMap.lineMap_apply_module', add_comm] using
        (convex_closedBall
          (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius).mapsTo_lineMap hIterateBall hpBall ht
    have hSecondBound :
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fderiv ℝ method.constraint)
              (method.iterate k + s • (z - method.iterate k))‖ ≤
            LConstraint := by
      intro s hs
      have hSegBall :
          method.iterate k + s • (z - method.iterate k) ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        simpa [z, AffineMap.lineMap_apply_module', add_comm] using
          (convex_closedBall
            (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius).mapsTo_lineMap hIterateBall hzBall hs
      exact hLConstraintBound _ hSegBall
    have hDev :
        ‖fderiv ℝ method.constraint z - fderiv ℝ method.constraint (method.iterate k)‖ ≤
          LConstraint * ‖z - method.iterate k‖ := by
      exact
        norm_image_sub_le_of_segment_fderiv_bound
          (fderiv ℝ method.constraint)
          (fun w ↦ fderiv ℝ (fderiv ℝ method.constraint) w)
          convex_univ
          hConstraintFDerivGateaux
          (by simp)
          hSecondBound
          (by simp [z])
    have hSegNorm :
        ‖z - method.iterate k‖ ≤ ‖p - method.iterate k‖ := by
      have htNonneg : 0 ≤ t := ht.1
      have htLeOne : t ≤ 1 := ht.2
      have hzSub : z - method.iterate k = t • (p - method.iterate k) := by
        dsimp [z]
        abel_nf
      calc
        ‖z - method.iterate k‖ = ‖t • (p - method.iterate k)‖ := by rw [hzSub]
        _ = |t| * ‖p - method.iterate k‖ := norm_smul t (p - method.iterate k)
        _ = t * ‖p - method.iterate k‖ := by rw [abs_of_nonneg htNonneg]
        _ ≤ 1 * ‖p - method.iterate k‖ := by
          exact mul_le_mul_of_nonneg_right htLeOne (norm_nonneg _)
        _ = ‖p - method.iterate k‖ := by ring
    exact le_trans hDev <| mul_le_mul_of_nonneg_left hSegNorm hLConstraintNonneg
  have hIterateConstraint :
      method.constraint (method.iterate k) = 0 :=
    method.constraint_iterate_eq_zero_of_active k hk hactive
  have hSliceLinear :
      fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k) =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l -
              (method.iterate k).2) := by
    have hUncurryConstraint :
        Function.uncurry (fun xB xN ↦ method.constraint (xB, xN)) = method.constraint := by
      funext q
      cases q
      rfl
    have hSplit :
        p - method.iterate k =
          (0,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l -
            (method.iterate k).2) := by
      ext <;> simp [p]
    rw [hSplit]
    calc
      fderiv ℝ method.constraint (method.iterate k)
          (0,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l -
            (method.iterate k).2) =
        fderiv ℝ
            (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
              method.constraint (yB, (method.iterate k).2))
            (method.iterate k).1
            0 +
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l -
                (method.iterate k).2) := by
              simpa [hUncurryConstraint] using
                (uncurryConstraintFDeriv_apply_eq_sum
                  (fun xB xN ↦ method.constraint (xB, xN))
                  (method.iterate k).1
                  (method.iterate k).2
                  0
                  (generalizedReducedGradientStageTrialNonbasic
                      method.iterate
                      method.reducedGradient
                      method.initialStepSize
                      k
                      l -
                    (method.iterate k).2)
                  ((hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable
                    (by norm_num) (method.iterate k)))
      _ =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l -
              (method.iterate k).2) := by
              simp
  have hRemainder :
      ‖method.constraint p - method.constraint (method.iterate k) -
          fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k)‖ ≤
        (LConstraint * ‖p - method.iterate k‖) * ‖p - method.iterate k‖ := by
    -- Apply the full-space Taylor remainder theorem to the frozen Step 4 slice.
    exact
      norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
        method.constraint
        (fun z ↦ fderiv ℝ method.constraint z)
        convex_univ
        hConstraintGateaux
        hSliceDeviationBound
        (by simp [p])
        (by simp)
  have hpDispNorm :
      ‖p - method.iterate k‖ = τ := by
    -- The frozen Step 4 slice changes only the nonbasic coordinate, with norm `τ`.
    dsimp [p, τ]
    have hAbsInitial :
        |method.initialStepSize k| = method.initialStepSize k := by
      exact abs_of_pos (method.initialStepSize_pos k hk hnext)
    have hTauNonneg :
        0 ≤ method.initialStepSize k / 2 ^ l * ‖method.reducedGradient k‖ := by
      exact
        mul_nonneg
          (div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _))
          (norm_nonneg _)
    simp [generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
      generalizedReducedGradientTrialStepSize, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      hAbsInitial, hTauNonneg]
  calc
    ‖fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l -
            (method.iterate k).2) -
        method.constraint
          ((method.iterate k).1,
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l)‖ =
      ‖method.constraint p - method.constraint (method.iterate k) -
          fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k)‖ := by
        let sliceResidual :
            EuclideanSpace ℝ (Fin basicDim) :=
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l -
                (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1,
                generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l)
        have hResidualEq :
            method.constraint p - method.constraint (method.iterate k) -
                fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k) =
              -sliceResidual := by
          rw [hIterateConstraint, hSliceLinear]
          simp [sliceResidual, p, sub_eq_add_neg]
        calc
          ‖sliceResidual‖ = ‖-sliceResidual‖ := by rw [norm_neg]
          _ = ‖method.constraint p - method.constraint (method.iterate k) -
                fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k)‖ := by
              rw [hResidualEq]
    _ ≤ (LConstraint * ‖p - method.iterate k‖) * ‖p - method.iterate k‖ := hRemainder
    _ = LConstraint * τ ^ (2 : ℕ) := by rw [hpDispNorm]; ring

/-- Helper for Chapter11 Theorem 11.3.2: the compact first-correction tube and multiplier bound
from `method.hasUniformFirstCorrectionTailControl` package exactly the quadratic first-correction
models used by the non-`atBot` contradiction route. -/
private lemma hasUniformFirstCorrectionEstimates_of_tailControl
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GeneralizedReducedGradientSufficientDecreaseMethod.toRun method))
    (hTailControl : method.hasUniformFirstCorrectionTailControl) :
    method.hasUniformFirstCorrectionEstimates := by
  rcases hTailControl with ⟨tube, hTubeCompact, Mmult, hMmultPos, hTubeSegment, hMultiplierBound⟩
  rcases hBoundedABInv with ⟨CAB, hCABnonneg, hCABBound⟩
  let tubeBallRadius0 : ℝ := Classical.choose (hTubeCompact.isBounded.subset_closedBall (0 : _))
  have hTubeSubsetBall0 :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) tubeBallRadius0 :=
    Classical.choose_spec (hTubeCompact.isBounded.subset_closedBall (0 : _))
  let tubeBallRadius : ℝ := max tubeBallRadius0 0
  have hTubeRadiusNonneg : 0 ≤ tubeBallRadius := by
    dsimp [tubeBallRadius]
    exact le_max_right _ _
  have hTubeSubsetBall :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) tubeBallRadius := by
    intro z hz
    exact
      Metric.closedBall_subset_closedBall (le_max_left _ _)
        (hTubeSubsetBall0 hz)
  have hConstraintC1 :
      ContDiffOn ℝ 1 method.constraint Set.univ :=
    (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffOn
  have hObjectiveC1 :
      ContDiffOn ℝ 1 method.objective Set.univ :=
    (hC2f.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffOn
  have hConstraintFDerivC1 :
      ContDiffOn ℝ 1 (fderiv ℝ method.constraint) Set.univ := by
    -- Differentiate the `C²` constraint once to control the derivative field itself.
    simpa using hC2c.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
  have hObjectiveFDerivC1 :
      ContDiffOn ℝ 1 (fderiv ℝ method.objective) Set.univ := by
    -- The same derivative-field regularity is available for the `C²` objective.
    simpa using hC2f.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
  obtain ⟨BConstraint, hBConstraintNonneg, hBConstraintBound⟩ :=
    exists_bound_norm_fderiv_on_closedBall
      method.constraint
      hConstraintC1
      hTubeRadiusNonneg
  obtain ⟨LConstraint, hLConstraintNonneg, hLConstraintBound⟩ :=
    exists_bound_norm_fderiv_on_closedBall
      (fderiv ℝ method.constraint)
      hConstraintFDerivC1
      hTubeRadiusNonneg
  obtain ⟨LObjective, hLObjectiveNonneg, hLObjectiveBound⟩ :=
    exists_bound_norm_fderiv_on_closedBall
      (fderiv ℝ method.objective)
      hObjectiveFDerivC1
      hTubeRadiusNonneg
  have hConstraintGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.constraint z
        (fderiv ℝ method.constraint z) := by
    intro z hz
    -- The full constraint map carries the chapter Gateaux interface on the ambient product space.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        method.constraint
        isOpen_univ
        hConstraintC1
        (by simpa using hz)
  have hConstraintFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.constraint) z
        (fderiv ℝ (fderiv ℝ method.constraint) z) := by
    intro z hz
    -- Apply the same Chapter 1 Gateaux owner to the derivative field itself.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        (fderiv ℝ method.constraint)
        isOpen_univ
        hConstraintFDerivC1
        (by simpa using hz)
  have hObjectiveFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.objective) z
        (fderiv ℝ (fderiv ℝ method.objective) z) := by
    intro z hz
    -- The objective derivative field satisfies the same chapter interface.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        (fderiv ℝ method.objective)
        isOpen_univ
        hObjectiveFDerivC1
        (by simpa using hz)
  have hTrialResidualLinear :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ ≤
          BConstraint *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) := by
    intro k l hk hnext
    let p :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
      ((method.iterate k).1,
        generalizedReducedGradientStageTrialNonbasic
          method.iterate
          method.reducedGradient
          method.initialStepSize
          k
          l)
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hactive : method.active k := by
      -- Any continuing stage `k + 1` comes from an active stage `k`.
      have hContinue :
          method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
        have hActiveSucc :
            (1 ≤ k → method.active (k + 1)) ↔
              method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
          simpa using method.active_succ_iff k
        exact hActiveSucc.mp (fun _ ↦ hnext)
      exact hContinue.1
    have hIterateConstraint :
        method.constraint (method.iterate k) = 0 :=
      method.constraint_iterate_eq_zero_of_active k hk hactive
    have hIterateBall :
        method.iterate k ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius := by
      have hIterateInTube : method.iterate k ∈ tube := by
        simpa using hTubeSegment k l 0 hk hnext (by simp)
      exact hTubeSubsetBall hIterateInTube
    have hTrialPointBall :
        generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1 ∈
          Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
      have hTrialPointInTube :
          generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1 ∈
            tube := by
        simpa using hTubeSegment k l 1 hk hnext (by simp)
      exact hTubeSubsetBall hTrialPointInTube
    have hIterateNorm :
        ‖(method.iterate k).1‖ ≤ tubeBallRadius := by
      have hNorm :
          ‖method.iterate k‖ ≤ tubeBallRadius := by
        simpa [Metric.mem_closedBall] using hIterateBall
      exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).1
    have hTrialNonbasicNorm :
        ‖generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l‖ ≤ tubeBallRadius := by
      have hTrialPointSecondNorm :
          ‖(generalizedReducedGradientStageTrialPoint
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                method.iterate
                k
                l
                1).2‖ ≤
            tubeBallRadius := by
        have hNorm :
            ‖generalizedReducedGradientStageTrialPoint
                  method.constraint
                  method.basicJacobian
                  method.reducedGradient
                  method.initialStepSize
                  method.iterate
                  k
                  l
                  1‖ ≤
              tubeBallRadius := by
          simpa [Metric.mem_closedBall] using hTrialPointBall
        exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).2
      have hTrialNonbasicEq :
          (generalizedReducedGradientStageTrialPoint
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                method.iterate
                k
                l
                1).2 =
            generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l := by
        simp [generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint]
      exact hTrialNonbasicEq ▸ hTrialPointSecondNorm
    have hpBall :
        p ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius := by
      have hpNorm : ‖p‖ ≤ tubeBallRadius := by
        dsimp [p]
        simpa [Prod.norm_def] using max_le hIterateNorm hTrialNonbasicNorm
      simpa [Metric.mem_closedBall] using hpNorm
    have hbound :
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ method.constraint (method.iterate k + t • (p - method.iterate k))‖ ≤
            BConstraint := by
      intro t ht
      have hSegBall :
          method.iterate k + t • (p - method.iterate k) ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        -- The full segment from the iterate to the fixed-basic Step 4 slice stays inside the ball.
        simpa [AffineMap.lineMap_apply_module', add_comm] using
          (convex_closedBall
            (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius).mapsTo_lineMap hIterateBall hpBall ht
      exact hBConstraintBound _ hSegBall
    have hValueDiff :
        ‖method.constraint p - method.constraint (method.iterate k)‖ ≤
          BConstraint * ‖p - method.iterate k‖ := by
      -- A uniform derivative bound on the Step 4 slice gives the linear trial-residual estimate.
      exact
        norm_image_sub_le_of_segment_fderiv_bound
          method.constraint
          (fun z ↦ fderiv ℝ method.constraint z)
          convex_univ
          hConstraintGateaux
          (by simp [p])
          hbound
          (by simp)
    have hStepNonneg :
        0 ≤ generalizedReducedGradientTrialStepSize (method.initialStepSize k) l := by
      exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
    have hpDispNorm :
        ‖p - method.iterate k‖ = τ := by
      -- The fixed-basic Step 4 slice differs only in the nonbasic coordinate, with norm `τ`.
      dsimp [p, τ]
      have hAbsInitial :
          |method.initialStepSize k| = method.initialStepSize k := by
        exact abs_of_pos (method.initialStepSize_pos k hk hnext)
      have hTauNonneg :
          0 ≤ method.initialStepSize k / 2 ^ l * ‖method.reducedGradient k‖ := by
        exact mul_nonneg hStepNonneg (norm_nonneg _)
      simp [generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
        generalizedReducedGradientTrialStepSize, Prod.norm_def, norm_smul, Real.norm_eq_abs,
        hAbsInitial, hTauNonneg]
    calc
      ‖method.constraint
            ((method.iterate k).1,
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l)‖ =
          ‖method.constraint p - method.constraint (method.iterate k)‖ := by
            rw [hIterateConstraint]
            simp [p]
      _ ≤ BConstraint * ‖p - method.iterate k‖ := hValueDiff
      _ = BConstraint * τ := by rw [hpDispNorm]
  have hInverseBound :
      ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.basicJacobian k)⁻¹‖ ≤ CAB := by
    intro k hk hnext
    have hactive : method.active k := by
      have hContinue :
          method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
        have hActiveSucc :
            (1 ≤ k → method.active (k + 1)) ↔
              method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
          simpa using method.active_succ_iff k
        exact hActiveSucc.mp (fun _ ↦ hnext)
      exact hContinue.1
    simpa using hCABBound k hk hactive
  rcases
      firstCorrectionDisplacementLinearModel_of_inverseBound_and_trialResidualLinearBound
        method
        hCABnonneg
        hInverseBound
        hTrialResidualLinear with
    ⟨Mdisp, hMdispPos, hFirstCorrectionDisplacement⟩
  have hTrialResidualQuadratic_of_tailControlData :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l -
                (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1,
                generalizedReducedGradientStageTrialNonbasic
                  method.iterate
                  method.reducedGradient
                  method.initialStepSize
                  k
                  l)‖ ≤
          LConstraint *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
    intro k l hk hnext
    exact
      trialNonbasicConstraintResidualQuadratic_of_tailControlData
        method
        hC2c
        hTubeSubsetBall
        hTubeSegment
        hLConstraintNonneg
        hLConstraintBound
        hConstraintGateaux
        hConstraintFDerivGateaux
        hk
        hnext
  have hFirstCorrectionObjectiveQuadratic_of_tailControlData :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        let trialPoint :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
          generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1
        let τ : ℝ :=
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖
        method.objective trialPoint ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : Nat) +
            (LObjective * Mdisp ^ (2 : Nat) + Mmult * LConstraint) * τ ^ (2 : Nat) := by
    intro k l hk hnext
    let trialPoint :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
      generalizedReducedGradientStageTrialPoint
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    let d := trialPoint - method.iterate k
    have hactive : method.active k := by
      -- Any continuing stage `k + 1` comes from an active stage `k`.
      have hContinue :
          method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
        have hActiveSucc :
            (1 ≤ k → method.active (k + 1)) ↔
              method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
          simpa using method.active_succ_iff k
        exact hActiveSucc.mp (fun _ ↦ hnext)
      exact hContinue.1
    have hIterateBall :
        method.iterate k ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius := by
      have hIterateInTube : method.iterate k ∈ tube := by
        simpa using hTubeSegment k l 0 hk hnext (by simp)
      exact hTubeSubsetBall hIterateInTube
    have hTrialPointBall :
        trialPoint ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius := by
      have hTrialPointInTube :
          generalizedReducedGradientStageTrialPoint
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              method.iterate
              k
              l
              1 ∈
            tube := by
        simpa [trialPoint] using hTubeSegment k l 1 hk hnext (by simp)
      exact hTubeSubsetBall hTrialPointInTube
    have hFullDeviationBound :
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ method.objective (method.iterate k + t • d) -
              fderiv ℝ method.objective (method.iterate k)‖ ≤
            LObjective * ‖d‖ := by
      intro t ht
      let z := method.iterate k + t • d
      have hzBall :
          z ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        -- The explicit first-correction segment stays inside the compact control ball.
        simpa [z, d, AffineMap.lineMap_apply_module', add_comm] using
          (convex_closedBall
            (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius).mapsTo_lineMap hIterateBall hTrialPointBall ht
      have hSecondBound :
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ‖fderiv ℝ (fderiv ℝ method.objective)
                (method.iterate k + s • (z - method.iterate k))‖ ≤
              LObjective := by
        intro s hs
        have hSegBall :
            method.iterate k + s • (z - method.iterate k) ∈ Metric.closedBall (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
              tubeBallRadius := by
          simpa [z, AffineMap.lineMap_apply_module', add_comm] using
            (convex_closedBall
              (0 :
                EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
              tubeBallRadius).mapsTo_lineMap hIterateBall hzBall hs
        exact hLObjectiveBound _ hSegBall
      have hDev :
          ‖fderiv ℝ method.objective z - fderiv ℝ method.objective (method.iterate k)‖ ≤
            LObjective * ‖z - method.iterate k‖ := by
        exact
          norm_image_sub_le_of_segment_fderiv_bound
            (fderiv ℝ method.objective)
            (fun w ↦ fderiv ℝ (fderiv ℝ method.objective) w)
            convex_univ
            hObjectiveFDerivGateaux
            (by simp)
            hSecondBound
            (by simp [z])
      have hSegNorm :
          ‖z - method.iterate k‖ ≤ ‖d‖ := by
        have htNonneg : 0 ≤ t := ht.1
        have htLeOne : t ≤ 1 := ht.2
        have hzSub : z - method.iterate k = t • d := by
          dsimp [z]
          abel_nf
        calc
          ‖z - method.iterate k‖ = ‖t • d‖ := by rw [hzSub]
          _ = |t| * ‖d‖ := norm_smul t d
          _ = t * ‖d‖ := by rw [abs_of_nonneg htNonneg]
          _ ≤ 1 * ‖d‖ := by
            exact mul_le_mul_of_nonneg_right htLeOne (norm_nonneg _)
          _ = ‖d‖ := by ring
      exact le_trans hDev <| mul_le_mul_of_nonneg_left hSegNorm hLObjectiveNonneg
    have hMultiplierResidualQuadratic :
        ‖inner ℝ (method.multiplier k)
            (fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l -
                  (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1,
                  generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l))‖ ≤
          Mmult * (LConstraint * τ ^ (2 : Nat)) := by
      -- Route correction: reuse the extracted frozen-slice Step 4 residual instead of replaying
      -- the same Taylor argument inside the objective branch.
      calc
        ‖inner ℝ (method.multiplier k)
            (fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l -
                  (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1,
                  generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l))‖ ≤
            ‖method.multiplier k‖ *
              ‖fderiv ℝ
                  (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                    method.constraint ((method.iterate k).1, yN))
                  (method.iterate k).2
                  (generalizedReducedGradientStageTrialNonbasic
                      method.iterate
                      method.reducedGradient
                      method.initialStepSize
                      k
                      l -
                    (method.iterate k).2) -
                method.constraint
                  ((method.iterate k).1,
                    generalizedReducedGradientStageTrialNonbasic
                      method.iterate
                      method.reducedGradient
                      method.initialStepSize
                      k
                      l)‖ := by
                exact firstCorrectionMultiplierResidual_le_multiplierNorm_mul method k l
        _ ≤ Mmult *
              ‖fderiv ℝ
                  (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                    method.constraint ((method.iterate k).1, yN))
                  (method.iterate k).2
                  (generalizedReducedGradientStageTrialNonbasic
                      method.iterate
                      method.reducedGradient
                      method.initialStepSize
                      k
                      l -
                    (method.iterate k).2) -
                method.constraint
                  ((method.iterate k).1,
                    generalizedReducedGradientStageTrialNonbasic
                      method.iterate
                      method.reducedGradient
                      method.initialStepSize
                      k
                      l)‖ := by
                exact
                  mul_le_mul_of_nonneg_right
                    (hMultiplierBound k hk hnext)
                    (norm_nonneg _)
        _ ≤ Mmult * (LConstraint * τ ^ (2 : Nat)) := by
                exact
                  mul_le_mul_of_nonneg_left
                    (hTrialResidualQuadratic_of_tailControlData k l hk hnext)
                    hMmultPos.le
    have hObjectiveBound :=
      firstCorrectionObjectiveUpper_le_of_fderivDeviation_and_trialResidual
        method
        hk
        hactive
        hC2f
        hFullDeviationBound
        hMultiplierResidualQuadratic
    have hDisplacementSq :
        LObjective * ‖d‖ ^ (2 : ℕ) ≤
          LObjective * (Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ)) := by
      -- Convert the linear displacement estimate into the required quadratic bound.
      have hDispLe : ‖d‖ ≤ Mdisp * τ := hFirstCorrectionDisplacement k l hk hnext
      have hSqLe : ‖d‖ ^ (2 : ℕ) ≤ (Mdisp * τ) ^ (2 : ℕ) := by
        exact pow_le_pow_left₀ (norm_nonneg _) hDispLe 2
      have hMulSq :
          (Mdisp * τ) ^ (2 : ℕ) = Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ) := by ring
      calc
        LObjective * ‖d‖ ^ (2 : ℕ) ≤ LObjective * ((Mdisp * τ) ^ (2 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hSqLe hLObjectiveNonneg
        _ = LObjective * (Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ)) := by rw [hMulSq]
    calc
      method.objective trialPoint ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : Nat) +
          LObjective * ‖d‖ ^ (2 : ℕ) +
          Mmult * (LConstraint * τ ^ (2 : Nat)) := by
            simpa [trialPoint, d, pow_two, mul_assoc] using hObjectiveBound
      _ ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : Nat) +
          LObjective * (Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ)) +
          Mmult * (LConstraint * τ ^ (2 : Nat)) := by
            have hPrefix :=
              add_le_add_left
                hDisplacementSq
                (method.objective (method.iterate k) -
                  generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                    ‖method.reducedGradient k‖ ^ (2 : Nat))
            simpa [add_assoc, add_left_comm, add_comm] using hPrefix
      _ =
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : Nat) +
          (LObjective * Mdisp ^ (2 : Nat) + Mmult * LConstraint) * τ ^ (2 : Nat) := by
            ring
  let KConstraint : ℝ := max (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) 1
  let KObjective : ℝ := max (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) 1
  refine ⟨KConstraint, by
    -- Keep one positive constraint-model constant dominating the exact quadratic coefficient.
    dsimp [KConstraint]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _), KObjective, by
    -- Keep one positive objective-model constant dominating the exact quadratic coefficient.
    dsimp [KObjective]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _), ?_, ?_⟩
  · intro k l hk hnext
    -- Route correction: the bridge now packages the local remainder estimates instead of trying
    -- to use the tail-control data directly in the theorem body.
    let trialPoint :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
      generalizedReducedGradientStageTrialPoint
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hConstraintQuadratic :
        ‖method.constraint trialPoint‖ ≤
          (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) * τ ^ (2 : Nat) := by
      let p :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
        ((method.iterate k).1,
          generalizedReducedGradientStageTrialNonbasic
            method.iterate
            method.reducedGradient
            method.initialStepSize
            k
            l)
      let d := trialPoint - method.iterate k
      have hactive : method.active k := by
        -- A continuing stage `k + 1` comes from an active stage `k`.
        have hContinue :
            method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
          have hActiveSucc :
              (1 ≤ k → method.active (k + 1)) ↔
                method.active k ∧ method.ε < ‖method.reducedGradient k‖ := by
            simpa using method.active_succ_iff k
          exact hActiveSucc.mp (fun _ ↦ hnext)
        exact hContinue.1
      have hcAll : Differentiable ℝ method.constraint :=
        (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable (by norm_num)
      have hc : DifferentiableAt ℝ method.constraint (method.iterate k) := hcAll (method.iterate k)
      have hIterateBall :
          method.iterate k ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        have hIterateInTube : method.iterate k ∈ tube := by
          simpa using hTubeSegment k l 0 hk hnext (by simp)
        exact hTubeSubsetBall hIterateInTube
      have hTrialPointBall :
          trialPoint ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        have hTrialPointInTube :
            generalizedReducedGradientStageTrialPoint
                method.constraint
                method.basicJacobian
                method.reducedGradient
                method.initialStepSize
                method.iterate
                k
                l
                1 ∈
              tube := by
          simpa [trialPoint] using hTubeSegment k l 1 hk hnext (by simp)
        exact hTubeSubsetBall hTrialPointInTube
      have hIterateNorm :
          ‖(method.iterate k).1‖ ≤ tubeBallRadius := by
        have hNorm :
            ‖method.iterate k‖ ≤ tubeBallRadius := by
          simpa [Metric.mem_closedBall] using hIterateBall
        exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).1
      have hTrialNonbasicNorm :
          ‖generalizedReducedGradientStageTrialNonbasic
              method.iterate
              method.reducedGradient
              method.initialStepSize
              k
              l‖ ≤ tubeBallRadius := by
        have hTrialPointSecondNorm :
            ‖(generalizedReducedGradientStageTrialPoint
                  method.constraint
                  method.basicJacobian
                  method.reducedGradient
                  method.initialStepSize
                  method.iterate
                  k
                  l
                  1).2‖ ≤
              tubeBallRadius := by
          have hNorm :
              ‖generalizedReducedGradientStageTrialPoint
                    method.constraint
                    method.basicJacobian
                    method.reducedGradient
                    method.initialStepSize
                    method.iterate
                    k
                    l
                    1‖ ≤
                tubeBallRadius := by
            simpa [Metric.mem_closedBall] using hTrialPointBall
          exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).2
        have hTrialNonbasicEq :
            (generalizedReducedGradientStageTrialPoint
                  method.constraint
                  method.basicJacobian
                  method.reducedGradient
                  method.initialStepSize
                  method.iterate
                  k
                  l
                  1).2 =
              generalizedReducedGradientStageTrialNonbasic
                method.iterate
                method.reducedGradient
                method.initialStepSize
                k
                l := by
          simp [generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint]
        exact hTrialNonbasicEq ▸ hTrialPointSecondNorm
      have hpBall :
          p ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        have hNorm : ‖p‖ ≤ tubeBallRadius := by
          dsimp [p]
          simpa [Prod.norm_def] using max_le hIterateNorm hTrialNonbasicNorm
        simpa [Metric.mem_closedBall] using hNorm
      have hFullDeviationBound :
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖fderiv ℝ method.constraint (method.iterate k + t • d) -
                fderiv ℝ method.constraint (method.iterate k)‖ ≤
              LConstraint * ‖d‖ := by
        intro t ht
        let z := method.iterate k + t • d
        have hzBall :
            z ∈ Metric.closedBall (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
              tubeBallRadius := by
          -- The explicit first-correction segment stays inside the compact control ball.
          simpa [z, d, AffineMap.lineMap_apply_module', add_comm] using
            (convex_closedBall
              (0 :
                EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
              tubeBallRadius).mapsTo_lineMap hIterateBall hTrialPointBall ht
        have hSecondBound :
            ∀ s ∈ Set.Icc (0 : ℝ) 1,
              ‖fderiv ℝ (fderiv ℝ method.constraint)
                  (method.iterate k + s • (z - method.iterate k))‖ ≤
                LConstraint := by
          intro s hs
          have hSegBall :
              method.iterate k + s • (z - method.iterate k) ∈ Metric.closedBall (0 :
                EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
                tubeBallRadius := by
            -- Every subsegment from the iterate to a segment point stays in the same ball.
            simpa [z, AffineMap.lineMap_apply_module', add_comm] using
              (convex_closedBall
                (0 :
                  EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
                tubeBallRadius).mapsTo_lineMap hIterateBall hzBall hs
          exact hLConstraintBound _ hSegBall
        have hDev :
            ‖fderiv ℝ method.constraint z - fderiv ℝ method.constraint (method.iterate k)‖ ≤
              LConstraint * ‖z - method.iterate k‖ := by
          exact
            norm_image_sub_le_of_segment_fderiv_bound
              (fderiv ℝ method.constraint)
              (fun w ↦ fderiv ℝ (fderiv ℝ method.constraint) w)
              convex_univ
              hConstraintFDerivGateaux
              (by simp)
              hSecondBound
              (by simp [z])
        have hSegNorm :
            ‖z - method.iterate k‖ ≤ ‖d‖ := by
          have htNonneg : 0 ≤ t := ht.1
          have htLeOne : t ≤ 1 := ht.2
          have hzSub : z - method.iterate k = t • d := by
            dsimp [z]
            abel_nf
          calc
            ‖z - method.iterate k‖ = ‖t • d‖ := by rw [hzSub]
            _ = |t| * ‖d‖ := norm_smul t d
            _ = t * ‖d‖ := by rw [abs_of_nonneg htNonneg]
            _ ≤ 1 * ‖d‖ := by
              exact mul_le_mul_of_nonneg_right htLeOne (norm_nonneg _)
            _ = ‖d‖ := by ring
        exact le_trans hDev <| mul_le_mul_of_nonneg_left hSegNorm hLConstraintNonneg
      have hTrialResidualQuadratic :
          ‖fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l -
                  (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1,
                  generalizedReducedGradientStageTrialNonbasic
                    method.iterate
                    method.reducedGradient
                    method.initialStepSize
                    k
                    l)‖ ≤
            LConstraint * τ ^ (2 : ℕ) := by
        dsimp [τ]
        exact hTrialResidualQuadratic_of_tailControlData k l hk hnext
      have hConstraintBound :=
        firstCorrectionConstraintNorm_le_of_fderivDeviation_and_trialResidual
          method
          hk
          hactive
          hC2c
          hFullDeviationBound
          hTrialResidualQuadratic
      have hDisplacementSq :
          LConstraint * ‖d‖ ^ (2 : ℕ) ≤
            LConstraint * (Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ)) := by
        -- Convert the linear displacement estimate into the required quadratic bound.
        have hDispLe : ‖d‖ ≤ Mdisp * τ := hFirstCorrectionDisplacement k l hk hnext
        have hSqLe : ‖d‖ ^ (2 : ℕ) ≤ (Mdisp * τ) ^ (2 : ℕ) := by
          exact pow_le_pow_left₀ (norm_nonneg _) hDispLe 2
        have hMulSq :
            (Mdisp * τ) ^ (2 : ℕ) = Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ) := by ring
        calc
          LConstraint * ‖d‖ ^ (2 : ℕ) ≤ LConstraint * ((Mdisp * τ) ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hSqLe hLConstraintNonneg
          _ = LConstraint * (Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ)) := by rw [hMulSq]
      -- Combine the full-space corrected-point remainder with the shared Step 4 residual bound.
      calc
        ‖method.constraint trialPoint‖ ≤
          LConstraint * ‖d‖ * ‖d‖ + LConstraint * τ ^ (2 : ℕ) := by
            simpa [trialPoint, d, pow_two] using hConstraintBound
        _ = LConstraint * ‖d‖ ^ (2 : ℕ) + LConstraint * τ ^ (2 : ℕ) := by ring
        _ ≤ LConstraint * (Mdisp ^ (2 : ℕ) * τ ^ (2 : ℕ)) + LConstraint * τ ^ (2 : ℕ) := by
            exact add_le_add hDisplacementSq le_rfl
        _ = (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) * τ ^ (2 : ℕ) := by ring
    calc
      ‖method.constraint
          (generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1)‖ = ‖method.constraint trialPoint‖ := by rfl
      _ ≤ (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) * τ ^ (2 : Nat) := hConstraintQuadratic
      _ ≤ KConstraint * τ ^ (2 : Nat) := by
          dsimp [KConstraint]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro k l hk hnext
    let trialPoint :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
      generalizedReducedGradientStageTrialPoint
        method.constraint
        method.basicJacobian
        method.reducedGradient
        method.initialStepSize
        method.iterate
        k
        l
        1
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hObjectiveQuadratic :
        method.objective trialPoint ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : Nat) +
            (LObjective * Mdisp ^ (2 : Nat) + Mmult * LConstraint) * τ ^ (2 : Nat) := by
      -- Reuse the shared frozen-slice residual together with the objective wrapper.
      dsimp [trialPoint, τ]
      exact hFirstCorrectionObjectiveQuadratic_of_tailControlData k l hk hnext
    calc
      method.objective
          (generalizedReducedGradientStageTrialPoint
            method.constraint
            method.basicJacobian
            method.reducedGradient
            method.initialStepSize
            method.iterate
            k
            l
            1) = method.objective trialPoint := by rfl
      _ ≤ method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : Nat) +
            (LObjective * Mdisp ^ (2 : Nat) + Mmult * LConstraint) * τ ^ (2 : Nat) :=
        hObjectiveQuadratic
      _ ≤ method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : Nat) +
            KObjective * τ ^ (2 : Nat) := by
          gcongr
          dsimp [KObjective]
          exact le_max_left _ _

/-- Helper for Chapter11 Theorem 11.3.2: this private analytic bridge is parameterized by the
fixed-`δ` first-correction quadratic-control package
`method.hasUniformFirstCorrectionEstimates`, keeping the Step 5 / Step 7 analytic control
internal to this file rather than exposing it in the source-facing theorem header. -/
private lemma firstCorrectionModels_of_contDiff_and_inverseBound_on_largeGradientTail
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GeneralizedReducedGradientSufficientDecreaseMethod.toRun method))
    (hFirstCorrectionAnalytic : method.hasUniformFirstCorrectionEstimates)
    {δ : ℝ}
    (hδpos : 0 < δ) :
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
                ‖method.reducedGradient k‖)^2) ∧
        (∀ k l, 1 ≤ k → method.active (k + 1) →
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
                  ‖method.reducedGradient k‖)^2) := by
  have _ := hC2f
  have _ := hC2c
  have _ := hBoundedABInv
  have _ := hδpos
  exact hFirstCorrectionAnalytic

/-- Helper for Chapter11 Theorem 11.3.2: on a tail where `δ ≤ ‖g̃ₖ‖`, the theorem-local fixed-`δ`
quadratic first-correction models turn a sufficiently small trial-step product into acceptance
of some correction at that backtracking depth. -/
private lemma acceptedCorrection_exists_of_smallProduct
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GeneralizedReducedGradientSufficientDecreaseMethod.toRun method))
    (hFirstCorrectionAnalytic : method.hasUniformFirstCorrectionEstimates)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {δ : ℝ}
    (hδpos : 0 < δ) :
    ∃ η ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        δ ≤ ‖method.reducedGradient k‖ →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          η →
        ∃ j,
          generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
              method.objective
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              β
              method.εBar
              method.maxCorrections
              method.iterate
              k
              l =
            some j := by
  -- Route correction: the live contradiction only needs the fixed-`δ` first-correction bridge,
  -- not the stale global `HasUniformAcceptanceThreshold` wrapper.
  rcases
      firstCorrectionModels_of_contDiff_and_inverseBound_on_largeGradientTail
        method
        hC2f
        hC2c
        hBoundedABInv
        hFirstCorrectionAnalytic
        hδpos with
    ⟨KConstraint, hKConstraint, KObjective, hKObjective, hConstraintBound, hObjectiveUpper⟩
  exact
    acceptedCorrection_exists_of_firstCorrectionModels
      method
      hβ
      hδpos
      hKConstraint
      hConstraintBound
      hKObjective
      hObjectiveUpper

/-- Helper for Chapter11 Theorem 11.3.2: once the modified Step 7 search has a uniform acceptance
threshold and the Step 3 initial steplengths are uniformly bounded below, the recorded objective
drops already have the mixed lower bound needed by the shifted summability lemma. -/
private lemma acceptedObjectiveDrop_ge_min_uniformInitialLowerMulSq_or_norm
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hThreshold : method.HasUniformAcceptanceThreshold)
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ a ∈ Set.Ioi (0 : ℝ),
      ∃ C ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) →
          C *
              min
                (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
                (‖method.reducedGradient k‖) ≤
            method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  -- Normalize the accepted-step mixed decrease estimate with the uniform lower bound for
  -- `method.initialStepSize`.
  rcases initialStepSize_ge_uniform_of_boundedInverseNorm
      method hBoundedAlpha0Inv with
    ⟨a, ha, hInitialLower⟩
  rcases
      GeneralizedReducedGradientSufficientDecreaseMethod.acceptedObjectiveDrop_ge_min_initialMulSq_or_norm
        method hThreshold hβ with
    ⟨C, hCpos, hDrop⟩
  refine ⟨a, ha, C, hCpos, ?_⟩
  intro k hk hnext
  have hNormSqNonneg : 0 ≤ ‖method.reducedGradient k‖ ^ (2 : ℕ) := by
    exact pow_nonneg (norm_nonneg _) _
  have hMinLower :
      min
          (a * ‖method.reducedGradient k‖ ^ (2 : ℕ))
          (‖method.reducedGradient k‖) ≤
        min
          (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
          (‖method.reducedGradient k‖) := by
    apply min_le_min
    · exact
        mul_le_mul_of_nonneg_right
          (hInitialLower k hk hnext)
          hNormSqNonneg
    · rfl
  -- Push the uniform initial-step lower bound through the existing accepted-step mixed drop
  -- estimate.
  exact le_trans
    (mul_le_mul_of_nonneg_left hMinLower (show 0 ≤ C from (show 0 < C from hCpos).le))
    (hDrop k hk hnext)

/-- Helper for Chapter11 Theorem 11.3.2: on the non-`atBot` branch, the remaining work is the
shifted summability argument driven by the mixed lower bound on the recorded objective drops. -/
private lemma tendsto_reducedGradientNorm_zero_of_not_objective_tendsto_atBot
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod basicDim nonbasicDim β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GeneralizedReducedGradientSufficientDecreaseMethod.toRun method))
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hFirstCorrectionAnalytic : method.hasUniformFirstCorrectionEstimates)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    Tendsto (fun k : ℕ ↦ ‖method.reducedGradient k‖) atTop (nhds (0 : ℝ)) := by
  rcases initialStepSize_ge_uniform_of_boundedInverseNorm
      method hBoundedAlpha0Inv with
    ⟨a, ha, hInitialLower⟩
  have hAcceptedSq :
      Tendsto
          (fun k : ℕ ↦
            method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
          atTop
          (nhds (0 : ℝ)) :=
    acceptedTrialStepMulSq_tendsto_zero_of_notAtBot
      method hβ hε hNonterminating hObjective
  have hShifted :
      Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
    by_contra hNotShifted
    obtain ⟨δ, hδpos, hFreqGrad⟩ :=
      frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero method hNotShifted
    rcases
        acceptedCorrection_exists_of_smallProduct
          method
          hC2f
          hC2c
          hBoundedABInv
          hFirstCorrectionAnalytic
          hβ
          hδpos with
      ⟨η, hηpos, hAccept⟩
    have hShiftedAcceptedSq :
        Tendsto
            (fun i : ℕ ↦
              method.acceptedTrialStepSize (i + 1) *
                ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))
            atTop
            (nhds (0 : ℝ)) :=
      hAcceptedSq.comp (Filter.tendsto_add_atTop_nat 1)
    let θ : ℝ := min (a * δ ^ (2 : ℕ)) (η * δ / 2)
    have hθpos : 0 < θ := by
      -- Keep one positive threshold that simultaneously forces nonzero backtracking and
      -- smallness of the predecessor product.
      dsimp [θ]
      exact lt_min
        (mul_pos (show 0 < a from ha) (pow_pos hδpos _))
        (div_pos (mul_pos hηpos hδpos) (by norm_num))
    have hAcceptedSmall :
        ∀ᶠ i : ℕ in atTop,
          method.acceptedTrialStepSize (i + 1) *
              ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) <
            θ := by
      rw [Metric.tendsto_atTop] at hShiftedAcceptedSq
      rcases hShiftedAcceptedSq θ hθpos with ⟨N, hN⟩
      refine Filter.eventually_atTop.2 ⟨N, fun i hi ↦ ?_⟩
      have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
      have hnext : method.active (i + 2) :=
        hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
      have hStepNonneg : 0 ≤ method.acceptedTrialStepSize (i + 1) :=
        (acceptedTrialStepSize_pos_of_continue method hi1 hnext).le
      have hNonneg :
          0 ≤
            method.acceptedTrialStepSize (i + 1) *
              ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) := by
        exact mul_nonneg
          hStepNonneg
          (pow_nonneg (norm_nonneg _) _)
      simpa [Real.dist_eq, abs_of_nonneg hNonneg, abs_of_nonneg hStepNonneg, θ] using hN i hi
    have hEventuallyNotLarge :
        ∀ᶠ i : ℕ in atTop, ¬ δ ≤ ‖method.reducedGradient (i + 1)‖ := by
      refine hAcceptedSmall.mono fun i hSmall hGrad ↦ ?_
      have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
      have hnext : method.active (i + 2) :=
        hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
      have hBacktrackNe :
          method.acceptedBacktrack (i + 1) ≠ 0 := by
        -- The small accepted product forbids immediate acceptance when the reduced gradient is
        -- still bounded below by `δ`.
        refine acceptedBacktrack_ne_zero_of_smallAcceptedStepMulSq
          method
          hi1
          hnext
          (hInitialLower (i + 1) hi1 hnext)
          hδpos
          hGrad
          ?_
        exact lt_of_lt_of_le hSmall (by dsimp [θ]; exact min_le_left _ _)
      have hPredProdLe :
          generalizedReducedGradientTrialStepSize
              (method.initialStepSize (i + 1))
              (method.acceptedBacktrack (i + 1) - 1) *
              ‖method.reducedGradient (i + 1)‖ ≤
            (2 / δ) *
              (method.acceptedTrialStepSize (i + 1) *
                ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) :=
        predecessorTrialStepMul_le_of_largeGradient
          method
          hi1
          hnext
          hδpos
          hGrad
          hBacktrackNe
      have hPredProdSmall :
          generalizedReducedGradientTrialStepSize
              (method.initialStepSize (i + 1))
              (method.acceptedBacktrack (i + 1) - 1) *
              ‖method.reducedGradient (i + 1)‖ ≤
            η := by
        have hAcceptedLt :
            method.acceptedTrialStepSize (i + 1) *
                ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) <
              η * δ / 2 :=
          lt_of_lt_of_le hSmall (by dsimp [θ]; exact min_le_right _ _)
        have hScaledLt :
            (2 / δ) *
                (method.acceptedTrialStepSize (i + 1) *
                  ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) <
              η := by
          have hMulLt :
              2 *
                  (method.acceptedTrialStepSize (i + 1) *
                    ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ)) <
                η * δ := by
            nlinarith
          have hDivLt :
              (2 *
                  (method.acceptedTrialStepSize (i + 1) *
                    ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ))) / δ <
                η := by
            exact (div_lt_iff₀ hδpos).2 (by
              simpa [mul_comm, mul_left_comm, mul_assoc] using hMulLt)
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDivLt
        exact le_of_lt (lt_of_le_of_lt hPredProdLe hScaledLt)
      have hPredLt :
          method.acceptedBacktrack (i + 1) - 1 < method.acceptedBacktrack (i + 1) := by
        simpa [Nat.pred_eq_sub_one] using Nat.pred_lt hBacktrackNe
      have hRejected :
          generalizedReducedGradientStageAcceptedCorrectionBySufficientDecrease
              method.objective
              method.constraint
              method.basicJacobian
              method.reducedGradient
              method.initialStepSize
              β
              method.εBar
              method.maxCorrections
              method.iterate
              (i + 1)
              (method.acceptedBacktrack (i + 1) - 1) =
            none :=
        method.earlierBacktrackingRejected
          (i + 1)
          hi1
          hnext
          (method.acceptedBacktrack (i + 1) - 1)
          hPredLt
      rcases
          hAccept
            (i + 1)
            (method.acceptedBacktrack (i + 1) - 1)
            hi1
            hnext
            hGrad
            hPredProdSmall with
        ⟨j, hj⟩
      rw [hRejected] at hj
      simp at hj
    exact hFreqGrad hEventuallyNotLarge
  -- Remove the one-step shift to recover the original reduced-gradient sequence.
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hShifted

/-- Chapter11 Theorem 11.3.2

sun_yuan_otm_ch11_theorem_11_3_2_0516

Chapter11 Theorem 11.3.2: assume that the objective `f(x)` and constraint map `c(x)` of a
modified-Step-7 generalized reduced-gradient method satisfy that `f` and `c` are twice
continuously differentiable, that the Step 2 inverse-block bound of
`GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse` holds, and that the Step 3
initial steplength reciprocals `(α_k⁽⁰⁾)⁻¹` are uniformly bounded above on continuing stages. The
owner keeps the accepted Step 6 steplength and accepted Step 4/Step 5 trial point tied to the
recorded modified Step 7 sufficient-decrease search `(11.3.5)`. In the current owner model, the
uniform first-correction Taylor control used by the proof route is supplied through the canonical
side condition `method.hasUniformFirstCorrectionTailControl`, which packages one compact
first-correction tube and a uniform multiplier bound instead of exposing the theorem-local
quadratic model data in the public header. If `method.ε = 0` and the algorithm does not
terminate, then either the reduced-gradient norms satisfy `‖g̃_k‖ → 0` or the objective values
satisfy `f(x_k) → -∞`. -/
theorem tendsto_reducedGradientNorm_zero_or_objective_tendsto_atBot
    (β : ℝ)
    (method : @_root_.GeneralizedReducedGradientSufficientDecreaseMethod
      basicDim nonbasicDim β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GeneralizedReducedGradientSufficientDecreaseMethod.toRun method))
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hTailControl : method.hasUniformFirstCorrectionTailControl)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    Tendsto (fun k : ℕ ↦ ‖method.reducedGradient k‖) atTop (nhds (0 : ℝ)) ∨
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot := by
  by_cases hObjective : Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot
  · exact Or.inr hObjective
  · left
    -- Route correction: the theorem body now only does the final disjunction split; the compact
    -- tail-control hypothesis is repackaged once into the internal first-correction estimates.
    have hFirstCorrectionAnalytic :
        method.hasUniformFirstCorrectionEstimates :=
      hasUniformFirstCorrectionEstimates_of_tailControl
        method
        hC2f
        hC2c
        hBoundedABInv
        hTailControl
    exact
      tendsto_reducedGradientNorm_zero_of_not_objective_tendsto_atBot
        method
        hC2f
        hC2c
        hBoundedABInv
        hBoundedAlpha0Inv
        hFirstCorrectionAnalytic
        hβ
        hε
        hNonterminating
        hObjective

end GeneralizedReducedGradientMethod

end Chapter11Theorem1132
