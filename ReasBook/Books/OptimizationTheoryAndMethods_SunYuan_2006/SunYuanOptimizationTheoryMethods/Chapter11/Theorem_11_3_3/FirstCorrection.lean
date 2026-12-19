/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_24
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_3_1

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

section Chapter11Theorem1133

variable {basicDim nonbasicDim : ℕ}

namespace GeneralizedReducedGradientMethod

/-- Helper for Chapter11 Theorem 11.3.3: every continuing Step 7 accepted point strictly
decreases the objective along the shifted active tail. -/
lemma objectiveStrictDecrease_succ
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    ∀ k : ℕ, method.objective (method.iterate (k + 2)) <
      method.objective (method.iterate (k + 1)) := by
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hnext : method.active (k + 2) := by
    exact hNonterminating (k + 2) (Nat.succ_le_succ (Nat.zero_le (k + 1)))
  -- Rewrite the next iterate as the accepted Step 4/Step 5 point from stage `k + 1`.
  calc
    method.objective (method.iterate (k + 2))
        = method.objective (method.acceptedTrialPoint (k + 1)) := by
            rw [method.nextState_eq_acceptedTrialPoint_of_not_terminatedAtState hk hnext]
    _ < method.objective (method.iterate (k + 1)) :=
      method.acceptedTrialPoint_objectiveDecrease hk hnext

/-- Helper for Chapter11 Theorem 11.3.3: if the objective values do not tend to `-∞`, then the
shifted GRG objective tail converges to a finite lower bound. -/
lemma objectiveTailConverges_of_notAtBot
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    ∃ l : ℝ,
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) atTop (nhds l) ∧
        ∀ k : ℕ, l ≤ method.objective (method.iterate (k + 1)) := by
  have hanti : Antitone (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) := by
    -- Convert one-step strict decrease into an antitone tail objective sequence.
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact (method.objectiveStrictDecrease_succ hNonterminating k).le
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
      -- The limit point forces the tail into every right neighborhood of `l`.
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

/-- Helper for Chapter11 Theorem 11.3.3: the shifted GRG objective drops telescope exactly over
`Finset.range (N + 1)`. -/
lemma objectiveDropSum_range_eq
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim) :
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
      -- Append the next tail drop and cancel the middle objective term.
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

/-- Helper for Chapter11 Theorem 11.3.3: if the objective does not tend to `-∞`, then the
partial sums of the shifted GRG objective drops stay uniformly bounded above. -/
lemma objectiveDropPartialSums_bddAbove_of_notAtBot
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    ∃ B : ℝ,
      ∀ N : ℕ,
        Finset.sum (Finset.range (N + 1))
          (fun i ↦ method.objective (method.iterate (i + 1)) -
            method.objective (method.iterate (i + 2))) ≤ B := by
  rcases method.objectiveTailConverges_of_notAtBot hNonterminating hObjective with
    ⟨l, _, hlower⟩
  refine ⟨method.objective (method.iterate 1) - l, ?_⟩
  intro N
  -- Telescope the finite drop sum and then use the lower bound on the tail objective.
  rw [method.objectiveDropSum_range_eq N]
  linarith [hlower (N + 1)]

/-- Helper for Chapter11 Theorem 11.3.3: the source divergence condition `(11.3.7)` is
equivalent to divergence of the shifted partial sums indexed by `i + 1`. -/
lemma tailInitialStepSizeOverReducedGradientNormPartialSumsDiverge
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (h1137 :
      method.toRun.initialStepSizeOverReducedGradientNormPartialSumsDiverge) :
    Tendsto
      (fun N : ℕ ↦
        Finset.sum (Finset.range (N + 1))
          (fun i ↦ method.initialStepSize (i + 1) / ‖method.reducedGradient (i + 1)‖))
      atTop
      atTop := by
  have hShift :
      Tendsto
        (fun N : ℕ ↦
          Finset.sum (Finset.Icc 1 (N + 1))
            (fun k ↦ method.initialStepSize k / ‖method.reducedGradient k‖))
        atTop
        atTop := by
    have hShiftBase :
        Tendsto
          ((fun N : ℕ ↦
            Finset.sum (Finset.Icc 1 N)
              (fun k ↦ method.initialStepSize k / ‖method.reducedGradient k‖)) ∘
            fun a : ℕ ↦ a + 1)
          atTop
          atTop := by
      simpa [GeneralizedReducedGradientMethod.toRun,
        GeneralizedReducedGradientRun.initialStepSizeOverReducedGradientNormPartialSumsDiverge]
        using h1137.comp (Filter.tendsto_add_atTop_nat 1)
    convert hShiftBase using 1
    funext N
    rfl
  refine Tendsto.congr' ?_ hShift
  refine Filter.Eventually.of_forall fun N ↦ ?_
  let succEmbedding : ℕ ↪ ℕ :=
    ⟨fun i ↦ i + 1, by
      intro i j hij
      simpa [Nat.succ_eq_add_one] using Nat.succ.inj (by simpa [Nat.succ_eq_add_one] using hij)⟩
  have hMap :
      (Finset.range (N + 1)).map succEmbedding = Finset.Icc 1 (N + 1) := by
    ext k
    constructor
    · intro hk
      rcases Finset.mem_map.1 hk with ⟨i, hi, rfl⟩
      simp at hi
      simp [hi, succEmbedding]
    · intro hk
      rw [Finset.mem_Icc] at hk
      rcases hk with ⟨hk1, hk2⟩
      refine Finset.mem_map.2 ?_
      refine ⟨k - 1, ?_, ?_⟩
      · simp
        omega
      · simp [succEmbedding]
        omega
  -- Rewrite the `Finset.range` sum as the shifted `Finset.Icc` sum.
  change
    Finset.sum (Finset.Icc 1 (N + 1))
      (fun k ↦ method.initialStepSize k / ‖method.reducedGradient k‖) =
    Finset.sum (Finset.range (N + 1))
      (fun i ↦ method.initialStepSize (i + 1) / ‖method.reducedGradient (i + 1)‖)
  rw [← hMap]
  simp [succEmbedding]

/-- Helper for Chapter11 Theorem 11.3.3: `method.feasibleSetEncodesConstraintZeroSet` is the
current owner-modeling bridge saying that every point of the ambient feasible set satisfies the
equality constraint equation `method.constraint x = 0`. This packages modeling infrastructure for
`GeneralizedReducedGradientMethod`; it is not a new textbook assumption. -/
def feasibleSetEncodesConstraintZeroSet
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim) : Prop :=
  ∀ {x}, x ∈ method.feasibleSet → method.constraint x = 0

/-- A compact set containing the first-correction segments, and bounded
multipliers. There is no decrease assumption in this predicate. -/
def hasBoundedCorrectionTube
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim) : Prop :=
  ∃ tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)),
    IsCompact tube ∧
      ∃ M ∈ Set.Ioi (0 : ℝ),
        (∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
          method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube) ∧
        (∀ k, 1 ≤ k → method.active (k + 1) → ‖method.multiplier k‖ ≤ M)

/-- Helper for Chapter11 Theorem 11.3.3: `method.hasUniformFirstCorrectionTailControl` is the
canonical owner-level bridge for the bounded-tail / compactness / multiplier-control input that
the current formalization needs beyond the source-visible `C²` and Step 2 / Step 3 hypotheses.
It asks for one compact tube containing every explicit first-correction segment together with a
uniform bound on the Step 2 multipliers along continuing stages, plus the theorem-local large-step
branch saying that a fixed lower bound on `acceptedTrialStepSize k * ‖g̃ₖ‖` along a
`δ`-large-gradient tail forces a uniform positive lower bound on the accepted objective drop. -/
def hasUniformFirstCorrectionTailControl
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim) : Prop :=
  ∃ tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)),
    IsCompact tube ∧
      ∃ M ∈ Set.Ioi (0 : ℝ),
        (∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
          method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube) ∧
        (∀ k, 1 ≤ k → method.active (k + 1) → ‖method.multiplier k‖ ≤ M) ∧
        ∀ {δ τSmall : ℝ},
          0 < δ →
          0 < τSmall →
          ∃ c ∈ Set.Ioi (0 : ℝ),
            ∀ k, 1 ≤ k → method.active (k + 1) → method.active (k + 2) →
              δ ≤ ‖method.reducedGradient k‖ →
              τSmall ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ →
                c ≤ method.objective (method.iterate k) -
                  method.objective (method.iterate (k + 1))

/-- Helper for Chapter11 Theorem 11.3.3: `method.hasUniformFirstCorrectionEstimates`
records the theorem-local first-correction residual and objective Taylor-control constants
derived from `method.hasUniformFirstCorrectionTailControl`. This is internal analytic proof data
rather than the final source-facing theorem hypothesis. -/
def hasUniformFirstCorrectionEstimates
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim) : Prop :=
  ∃ KConstraint ∈ Set.Ioi (0 : ℝ),
    ∃ KObjective ∈ Set.Ioi (0 : ℝ),
      (∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint (method.trialPoint k l 1)‖ ≤
          KConstraint *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖)^2) ∧
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        method.objective (method.trialPoint k l 1) ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : ℕ) +
            KObjective *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖)^2

/-- Helper for Chapter11 Theorem 11.3.3: on a closed ball, a `C¹` map has one uniform bound on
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

/-- Helper for Chapter11 Theorem 11.3.3: every continuing iterate is equality-feasible once the
ambient feasible set is identified with the constraint zero set. -/
private lemma iterate_constraint_eq_zero_of_continue
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.constraint (method.iterate k) = 0 := by
  -- Read off that stage `k` is still active and therefore feasible.
  have hactive : method.active k :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hnext).1
  -- The feasible-set hypothesis identifies the current iterate with an equality-feasible point.
  exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)

/-- Helper for Chapter11 Theorem 11.3.3: the recorded accepted trial point is also
equality-feasible once the feasible set is identified with the constraint zero set. -/
private lemma acceptedTrialPoint_constraint_eq_zero_of_continue
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.constraint (method.acceptedTrialPoint k) = 0 := by
  -- The recorded accepted point becomes the next iterate, hence stays inside the feasible set.
  exact hFeasibleModel (method.acceptedTrialPoint_mem_feasibleSet hk hnext)

/-- Helper for Chapter11 Theorem 11.3.3: the recorded accepted trial point is already known to
strictly decrease the objective in the concrete accepted-point normal form. -/
private lemma acceptedTrialPoint_objective_lt_iterate_of_continue
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.objective (method.acceptedTrialPoint k) <
      method.objective (method.iterate k) := by
  -- Unfold the Step 7 acceptance predicate only after switching to the public accepted-point API.
  simpa [GeneralizedReducedGradientMethod.acceptedTrialPoint,
    GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientObjectiveAccepts,
    generalizedReducedGradientObjectiveAcceptsAt, generalizedReducedGradientTrialPointAt,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize] using
    method.acceptedTrialPoint_objectiveDecrease hk hnext

/-- Helper for Chapter11 Theorem 11.3.3: the explicit `j = 1` trial point is the first Step 5
Newton-style correction over the fixed Step 4 nonbasic trial. -/
private lemma trialPoint_one_eq_firstCorrection
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    method.trialPoint k l 1 =
      (generalizedReducedGradientCorrection
          method.constraint
          (method.basicJacobian k)
          (method.iterate k).1
          (method.trialNonbasic k l),
        method.trialNonbasic k l) := by
  -- Unfold the Step 5 recursion exactly once so the future analytic estimate can stay at `j = 1`.
  simp [GeneralizedReducedGradientMethod.trialPoint,
    GeneralizedReducedGradientMethod.trialNonbasic,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientTrialBasicAt,
    generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasicAt,
    generalizedReducedGradientTrialStepSize, generalizedReducedGradientCorrection]

/-- Helper for Chapter11 Theorem 11.3.3: the Step 4 nonbasic trial displacement is exactly the
canonical `-αₗ • g̃ₖ` direction. -/
private lemma trialNonbasic_sub_iterate_eq_neg_trialStepSize_smul
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    method.trialNonbasic k l - (method.iterate k).2 =
      - generalizedReducedGradientTrialStepSize (method.initialStepSize k) l •
        method.reducedGradient k := by
  -- Unfold the Step 4 update once so the later Taylor estimates can stay in the stable
  -- displacement spelling `-αₗ • g̃ₖ`.
  ext i
  simp [GeneralizedReducedGradientMethod.trialNonbasic,
    generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
    generalizedReducedGradientTrialStepSize]

/-- Helper for Chapter11 Theorem 11.3.3: the explicit first Step 5 correction exactly cancels the
frozen linearized constraint residual determined by `method.basicJacobian k`. -/
private lemma firstCorrectionLinearizedConstraint_eq_zero
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hactive : method.active k) :
    Matrix.toEuclideanLin (method.basicJacobian k).transpose
        ((method.trialPoint k l 1).1 - (method.iterate k).1) +
      method.constraint ((method.iterate k).1, method.trialNonbasic k l) = 0 := by
  have hBasicJacobianUnit : IsUnit (method.basicJacobian k) :=
    (Matrix.isUnit_iff_isUnit_det (method.basicJacobian k)).2
      (method.basicJacobian_nonsingular k hk hactive)
  let _ := hBasicJacobianUnit.invertible
  -- Rewrite the first Step 5 correction to the explicit Newton update before applying the
  -- inverse-transpose cancellation.
  rw [method.trialPoint_one_eq_firstCorrection]
  let cTrial : EuclideanSpace ℝ (Fin basicDim) :=
    method.constraint ((method.iterate k).1, method.trialNonbasic k l)
  have hCancel :
      Matrix.toEuclideanLin (method.basicJacobian k).transpose
          (Matrix.toEuclideanLin ((method.basicJacobian k)⁻¹).transpose cTrial) =
        cTrial := by
    ext i
    simp [cTrial, Matrix.toEuclideanLin_apply, ← Matrix.transpose_mul,
      Matrix.inv_mul_of_invertible]
  -- Push the explicit correction through the frozen Jacobian and cancel the inverse pair.
  calc
    Matrix.toEuclideanLin (method.basicJacobian k).transpose
          ((generalizedReducedGradientCorrection
                method.constraint
                (method.basicJacobian k)
                (method.iterate k).1
                (method.trialNonbasic k l) -
              (method.iterate k).1)) +
        method.constraint ((method.iterate k).1, method.trialNonbasic k l)
        =
      - Matrix.toEuclideanLin (method.basicJacobian k).transpose
          (Matrix.toEuclideanLin ((method.basicJacobian k)⁻¹).transpose cTrial) +
        cTrial := by
          simp [cTrial, generalizedReducedGradientCorrection]
    _ = -cTrial + cTrial := by rw [hCancel]
    _ = 0 := by abel

/-- Helper for Chapter11 Theorem 11.3.3: the first Step 5 basic displacement is exactly the
inverse-basic-Jacobian correction applied to the Step 4 trial residual. -/
private lemma firstCorrectionBasicDisplacement_eq
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    (method.trialPoint k l 1).1 - (method.iterate k).1 =
      -Matrix.toEuclideanLin
          ((method.basicJacobian k)⁻¹).transpose
          (method.constraint ((method.iterate k).1, method.trialNonbasic k l)) := by
  -- Normalize the first correction to the explicit inverse-times-residual form that the future
  -- analytic estimates need.
  rw [method.trialPoint_one_eq_firstCorrection]
  simp only [generalizedReducedGradientCorrection]
  abel_nf

/-- Helper for Chapter11 Theorem 11.3.3: the Step 4 nonbasic trial displacement has norm exactly
`αₖ,ₗ * ‖g̃ₖ‖`. -/
lemma trialNonbasic_sub_iterate_norm_eq_trialStepSize_mul
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    ‖method.trialNonbasic k l - (method.iterate k).2‖ =
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖ := by
  have hStepNonneg :
      0 ≤ generalizedReducedGradientTrialStepSize (method.initialStepSize k) l := by
    -- Continuing stages keep the dyadically scaled trial steplength nonnegative.
    exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
  -- Rewrite the Step 4 displacement to the stable `-αₖ,ₗ • g̃ₖ` form before taking norms.
  rw [method.trialNonbasic_sub_iterate_eq_neg_trialStepSize_smul k l]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hStepNonneg]

/-- Helper for Chapter11 Theorem 11.3.3: the norm of the first Step 5 basic displacement is the
norm of the inverse basic block acting on the Step 4 trial residual. -/
private lemma firstCorrectionBasicDisplacement_norm_eq_trialResidualAction
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    ‖(method.trialPoint k l 1).1 - (method.iterate k).1‖ =
      ‖Matrix.toEuclideanLin
          ((method.basicJacobian k)⁻¹).transpose
          (method.constraint ((method.iterate k).1, method.trialNonbasic k l))‖ := by
  -- Rewrite the first correction into the explicit inverse-times-residual normal form before
  -- taking norms.
  rw [method.firstCorrectionBasicDisplacement_eq k l]
  simp

/-- Helper for Chapter11 Theorem 11.3.3: a bound on the Step 2 inverse basic block converts the
Step 4 trial residual directly into a bound on the explicit first Step 5 basic displacement. -/
lemma firstCorrectionBasicDisplacement_le_of_inverseBound
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ} {C : ℝ}
    (hInverse : ‖(method.basicJacobian k)⁻¹‖ ≤ C) :
    ‖(method.trialPoint k l 1).1 - (method.iterate k).1‖ ≤
      C * ‖method.constraint ((method.iterate k).1, method.trialNonbasic k l)‖ := by
  let A : Matrix (Fin basicDim) (Fin basicDim) ℝ :=
    ((method.basicJacobian k)⁻¹).transpose
  let residual : EuclideanSpace ℝ (Fin basicDim) :=
    method.constraint ((method.iterate k).1, method.trialNonbasic k l)
  -- Rewrite the explicit first correction into one matrix action on the Step 4 trial residual.
  rw [method.firstCorrectionBasicDisplacement_norm_eq_trialResidualAction k l]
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

/-- Helper for Chapter11 Theorem 11.3.3: any basic-space vector controlled through the Step 2
basic block inherits the same inverse-block norm estimate. -/
private lemma basicVector_le_of_inverseBound_of_basicJacobianAction
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k : ℕ} {v r : EuclideanSpace ℝ (Fin basicDim)} {C : ℝ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hInverse : ‖(method.basicJacobian k)⁻¹‖ ≤ C)
    (hAction : Matrix.toEuclideanLin (method.basicJacobian k).transpose v = r) :
    ‖v‖ ≤ C * ‖r‖ := by
  have hBasicJacobianUnit : IsUnit (method.basicJacobian k) :=
    (Matrix.isUnit_iff_isUnit_det (method.basicJacobian k)).2
      (method.basicJacobian_nonsingular k hk hactive)
  let _ := hBasicJacobianUnit.invertible
  let A : Matrix (Fin basicDim) (Fin basicDim) ℝ :=
    ((method.basicJacobian k)⁻¹).transpose
  have hRecover :
      Matrix.toEuclideanLin A
          (Matrix.toEuclideanLin (method.basicJacobian k).transpose v) = v := by
    -- Apply the inverse-transpose action once to recover the original basic vector.
    ext i
    simp [A, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.mul_inv_of_invertible]
  have hResidualColNorm :
      ‖Matrix.replicateCol (Fin 1) r.ofLp‖ = ‖r‖ := by
    calc
      ‖Matrix.replicateCol (Fin 1) r.ofLp‖ = ‖WithLp.toLp 2 r.ofLp‖ := by
        exact Matrix.frobenius_norm_replicateCol r.ofLp
      _ = ‖r‖ := by
        simp
  -- Rewrite `v` through the inverse-transpose action before applying the same Frobenius bound as
  -- in the explicit first-correction estimate.
  calc
    ‖v‖ =
      ‖Matrix.toEuclideanLin A
          (Matrix.toEuclideanLin (method.basicJacobian k).transpose v)‖ := by
            rw [hRecover]
    _ = ‖Matrix.toEuclideanLin A r‖ := by rw [hAction]
    _ = ‖WithLp.toLp 2 (A.mulVec r.ofLp)‖ := by
          rw [Matrix.toEuclideanLin_apply]
    _ = ‖Matrix.replicateCol (Fin 1) (A.mulVec r.ofLp)‖ := by
          exact (Matrix.frobenius_norm_replicateCol (A.mulVec r.ofLp)).symm
    _ = ‖A * Matrix.replicateCol (Fin 1) r.ofLp‖ := by
          exact congrArg (fun M : Matrix (Fin basicDim) (Fin 1) ℝ ↦ ‖M‖)
            (Matrix.replicateCol_mulVec A r.ofLp).symm
    _ ≤ ‖A‖ * ‖Matrix.replicateCol (Fin 1) r.ofLp‖ := Matrix.frobenius_norm_mul A _
    _ = ‖A‖ * ‖r‖ := by
          rw [hResidualColNorm]
    _ = ‖(method.basicJacobian k)⁻¹‖ * ‖r‖ := by
          dsimp [A]
          rw [Matrix.frobenius_norm_transpose]
    _ ≤ C * ‖r‖ := mul_le_mul_of_nonneg_right hInverse (norm_nonneg _)

/-- Helper for Chapter11 Theorem 11.3.3: once the explicit first Step 5 basic displacement is
linear in `τ = αₖ,ₗ * ‖g̃ₖ‖`, the full public trial-point displacement is also linear in `τ`. -/
private lemma firstCorrectionDisplacement_le_of_basicDisplacementLinearBound
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {B : ℝ}
    (_hB : B ∈ Set.Ioi (0 : ℝ))
    (hBasicDisp :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖(method.trialPoint k l 1).1 - (method.iterate k).1‖ ≤
          B *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖)) :
    ∃ M ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.trialPoint k l 1 - method.iterate k‖ ≤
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
    method.trialPoint k l 1
  let trialN :
      EuclideanSpace ℝ (Fin nonbasicDim) :=
    method.trialNonbasic k l
  let basicDisp :
      EuclideanSpace ℝ (Fin basicDim) :=
    (method.trialPoint k l 1).1 - (method.iterate k).1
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
      (method.trialNonbasic_sub_iterate_norm_eq_trialStepSize_mul hk hnext).le
  have hSplit :
      trialPoint - method.iterate k = (basicDisp, trialN - (method.iterate k).2) := by
    -- Split the public trial-point displacement into its basic and nonbasic coordinates.
    ext <;> simp [trialPoint, basicDisp, trialN, GeneralizedReducedGradientMethod.trialPoint,
      GeneralizedReducedGradientMethod.trialBasic, GeneralizedReducedGradientMethod.trialNonbasic,
      generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
      generalizedReducedGradientStageTrialBasic, generalizedReducedGradientTrialBasicAt,
      generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasicAt,
      generalizedReducedGradientTrialStepSize]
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

/-- Helper for Chapter11 Theorem 11.3.3: once the Step 4 trial residual is linearly controlled
in `τ = αₖ,ₗ * ‖g̃ₖ‖`, the uniform inverse-block bound upgrades that control to the full explicit
first-correction displacement. -/
private lemma firstCorrectionDisplacementLinearModel
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {CAB CResidual : ℝ}
    (hCABnonneg : 0 ≤ CAB)
    (hInverse :
      ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.basicJacobian k)⁻¹‖ ≤ CAB)
    (hResidual :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint ((method.iterate k).1, method.trialNonbasic k l)‖ ≤
          CResidual *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖)) :
    ∃ M ∈ Set.Ioi (0 : ℝ),
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.trialPoint k l 1 - method.iterate k‖ ≤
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
    method.firstCorrectionDisplacement_le_of_basicDisplacementLinearBound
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
  -- First convert the trial residual into a basic-displacement bound, then package it with the
  -- already-proved full-space displacement wrapper.
  calc
    ‖(method.trialPoint k l 1).1 - (method.iterate k).1‖ ≤
      CAB * ‖method.constraint ((method.iterate k).1, method.trialNonbasic k l)‖ := by
        exact method.firstCorrectionBasicDisplacement_le_of_inverseBound (hInverse k hk hnext)
    _ ≤ CAB * (CResidual * τ) := by
        exact mul_le_mul_of_nonneg_left (hResidual k l hk hnext) hCABnonneg
    _ = (CAB * CResidual) * τ := by ring
    _ ≤ B * τ := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hτnonneg

/-- Helper for Chapter11 Theorem 11.3.3: the multiplier-weighted Step 4 residual is controlled
by the product of the multiplier norm and the residual norm. -/
private lemma firstCorrectionMultiplierResidual_le_multiplierNorm_mul
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    ‖inner ℝ (method.multiplier k)
        (fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1,
              method.trialNonbasic k l))‖ ≤
      ‖method.multiplier k‖ *
        ‖fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1,
              method.trialNonbasic k l)‖ := by
  let trialResidual : EuclideanSpace ℝ (Fin basicDim) :=
    fderiv ℝ
        (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
          method.constraint ((method.iterate k).1, yN))
        (method.iterate k).2
        (method.trialNonbasic k l - (method.iterate k).2) -
      method.constraint
        ((method.iterate k).1,
          method.trialNonbasic k l)
  -- This is the Cauchy-Schwarz estimate for the scalar multiplier pairing.
  simpa [trialResidual, Real.norm_eq_abs] using
    abs_real_inner_le_norm (method.multiplier k) trialResidual

/-- Helper for Chapter11 Theorem 11.3.3: the Step 4 nonbasic trial residual is controlled by a
segmentwise derivative-deviation bound for the frozen-`x_B` constraint slice. -/
private lemma trialNonbasicConstraintResidual_le_of_fderivDeviation
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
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
                (method.trialNonbasic k l - (method.iterate k).2)) -
            fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2‖ ≤
          ρ) :
    ‖method.constraint
          ((method.iterate k).1, method.trialNonbasic k l) -
        Matrix.toEuclideanLin
          (method.nonbasicJacobian k).transpose
          (method.trialNonbasic k l - (method.iterate k).2)‖ ≤
      ρ *
        ‖method.trialNonbasic k l - (method.iterate k).2‖ := by
  let trialN : EuclideanSpace ℝ (Fin nonbasicDim) := method.trialNonbasic k l
  let F :
      EuclideanSpace ℝ (Fin nonbasicDim) →
        EuclideanSpace ℝ (Fin basicDim) :=
    fun yN ↦ method.constraint ((method.iterate k).1, yN)
  have hGateaux :
      ∀ w ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ F w (fderiv ℝ F w) := by
    intro w hw
    -- The frozen-`x_B` slice inherits the Chapter 1 remainder interface from the global `C²`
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
      method.constraint (method.iterate k) = 0 := by
    exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)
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

/-- Helper for Chapter11 Theorem 11.3.3: along the explicit first Step 5 correction, the full
constraint derivative is exactly the nonbasic Step 4 slice residual. -/
private lemma firstCorrectionConstraintFDeriv_eq_trialResidual
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hc : DifferentiableAt ℝ method.constraint (method.iterate k)) :
    fderiv ℝ method.constraint (method.iterate k)
        (method.trialPoint k l 1 - method.iterate k) =
      fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (method.trialNonbasic k l - (method.iterate k).2) -
        method.constraint
          ((method.iterate k).1, method.trialNonbasic k l) := by
  let trialN : EuclideanSpace ℝ (Fin nonbasicDim) := method.trialNonbasic k l
  let basicDisp : EuclideanSpace ℝ (Fin basicDim) :=
    (method.trialPoint k l 1).1 - (method.iterate k).1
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
    -- The explicit first Step 5 correction cancels the Step 4 trial residual in the basic block.
    simpa [basicDisp, trialN] using
      eq_neg_of_add_eq_zero_left (firstCorrectionLinearizedConstraint_eq_zero method hk hactive)
  have hSplit :
      method.trialPoint k l 1 - method.iterate k =
        (basicDisp, trialN - (method.iterate k).2) := by
    ext <;> simp [basicDisp, trialN, GeneralizedReducedGradientMethod.trialPoint,
      GeneralizedReducedGradientMethod.trialBasic, GeneralizedReducedGradientMethod.trialNonbasic,
      generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
      generalizedReducedGradientStageTrialBasic, generalizedReducedGradientTrialBasicAt,
      generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasicAt,
      generalizedReducedGradientTrialStepSize]
  -- Expand the product derivative into the two coordinate slices and then use the exact basic
  -- cancellation from the explicit first correction.
  calc
    fderiv ℝ method.constraint (method.iterate k)
        (method.trialPoint k l 1 - method.iterate k) =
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

/-- Helper for Chapter11 Theorem 11.3.3: along the explicit first Step 5 correction, the full
objective derivative is the expected `-αₖ,ₗ ‖g̃ₖ‖²` term plus the multiplier-weighted Step 4
constraint residual. -/
private lemma firstCorrectionObjectiveFDeriv_eq_neg_trialStepMulSq_add_trialResidual
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hf : DifferentiableAt ℝ method.objective (method.iterate k)) :
    fderiv ℝ method.objective (method.iterate k)
        (method.trialPoint k l 1 - method.iterate k) =
      - generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ^ (2 : ℕ) +
        inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l)) := by
  let trialN : EuclideanSpace ℝ (Fin nonbasicDim) := method.trialNonbasic k l
  let basicDisp : EuclideanSpace ℝ (Fin basicDim) :=
    (method.trialPoint k l 1).1 - (method.iterate k).1
  let α : ℝ := generalizedReducedGradientTrialStepSize (method.initialStepSize k) l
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
    -- Rewrite the Step 4 displacement to the stable `-αₖ,ₗ • g̃ₖ` normal form before taking the
    -- inner product.
    rw [trialNonbasic_sub_iterate_eq_neg_trialStepSize_smul method k l]
    rw [neg_smul, inner_neg_right, inner_smul_right]
    simpa [α, real_inner_self_eq_norm_sq]
  have hSplit :
      method.trialPoint k l 1 - method.iterate k =
        (basicDisp, trialN - (method.iterate k).2) := by
    ext <;> simp [basicDisp, trialN, GeneralizedReducedGradientMethod.trialPoint,
      GeneralizedReducedGradientMethod.trialBasic, GeneralizedReducedGradientMethod.trialNonbasic,
      generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
      generalizedReducedGradientStageTrialBasic, generalizedReducedGradientTrialBasicAt,
      generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasicAt,
      generalizedReducedGradientTrialStepSize]
  -- Expand the full derivative into the two coordinate slices, isolate the negative
  -- `αₖ,ₗ ‖g̃ₖ‖²` contribution, and leave the remaining multiplier term as the exact Step 4
  -- residual that still needs quantitative control.
  calc
    fderiv ℝ method.objective (method.iterate k)
        (method.trialPoint k l 1 - method.iterate k) =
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

/-- Helper for Chapter11 Theorem 11.3.3: a full-space constraint remainder bound together with a
bound on the Step 4 nonbasic trial residual controls the explicit first Step 5 constraint norm. -/
private lemma firstCorrectionConstraintNorm_le_of_fderivDeviation_and_trialResidual
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    {k l : ℕ} {ρ R : ℝ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ
              method.constraint
              (method.iterate k + t •
                (method.trialPoint k l 1 - method.iterate k)) -
            fderiv ℝ method.constraint (method.iterate k)‖ ≤
          ρ)
    (hTrialResidual :
      ‖fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1, method.trialNonbasic k l)‖ ≤
        R) :
    ‖method.constraint (method.trialPoint k l 1)‖ ≤
      ρ * ‖method.trialPoint k l 1 - method.iterate k‖ + R := by
  let trialPoint :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    method.trialPoint k l 1
  let d := trialPoint - method.iterate k
  have hcAll : Differentiable ℝ method.constraint :=
    (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable (by norm_num)
  have hc : DifferentiableAt ℝ method.constraint (method.iterate k) := hcAll (method.iterate k)
  have hGateaux :
      ∀ w ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.constraint w
        (fderiv ℝ method.constraint w) := by
    intro w hw
    -- The full constraint map itself satisfies the Chapter 1 Gateaux interface on `Set.univ`.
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
      method.constraint (method.iterate k) = 0 := by
    exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)
  have hLinearPart :
      fderiv ℝ method.constraint (method.iterate k) d =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1, method.trialNonbasic k l) :=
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
    _ ≤ ρ * ‖d‖ + ‖fderiv ℝ method.constraint (method.iterate k) d‖ := by
          gcongr
    _ ≤ ρ * ‖d‖ + R := by
          rw [hLinearPart]
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_left hTrialResidual (ρ * ‖d‖)

/-- Helper for Chapter11 Theorem 11.3.3: a full-space objective Taylor remainder bound together
with direct control of the multiplier-weighted Step 4 trial residual gives the desired
first-order-plus-error upper model at the explicit first correction. -/
private lemma firstCorrectionObjectiveUpper_le_of_fderivDeviation_and_trialResidual
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ} {ρ R : ℝ}
    (hk : 1 ≤ k)
    (hactive : method.active k)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ
              method.objective
              (method.iterate k + t •
                (method.trialPoint k l 1 - method.iterate k)) -
            fderiv ℝ method.objective (method.iterate k)‖ ≤
          ρ)
    (hTrialResidual :
      ‖inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l))‖ ≤
        R) :
    method.objective (method.trialPoint k l 1) ≤
      method.objective (method.iterate k) -
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖ ^ (2 : Nat) +
        ρ * ‖method.trialPoint k l 1 - method.iterate k‖ +
        R := by
  let trialPoint :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    method.trialPoint k l 1
  let d := trialPoint - method.iterate k
  have hfAll : Differentiable ℝ method.objective :=
    (hC2f.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable (by norm_num)
  have hf : DifferentiableAt ℝ method.objective (method.iterate k) := hfAll (method.iterate k)
  have hGateaux :
      ∀ w ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.objective w
        (fderiv ℝ method.objective w) := by
    intro w hw
    -- The full objective map satisfies the Chapter 1 Gateaux interface on `Set.univ`.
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
                (method.trialNonbasic k l - (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1, method.trialNonbasic k l)) :=
    firstCorrectionObjectiveFDeriv_eq_neg_trialStepMulSq_add_trialResidual
      method hk hactive hf
  have hResidualLe :
      inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l)) ≤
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

/-- Helper for Chapter11 Theorem 11.3.3: the recorded accepted point already lies on the fixed
trial nonbasic slice determined by the accepted backtracking depth. -/
private lemma acceptedTrialPoint_eq_basicCoord_trialNonbasic
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k : ℕ) :
    method.acceptedTrialPoint k =
      ((method.acceptedTrialPoint k).1, method.trialNonbasic k (method.acceptedBacktrack k)) := by
  -- Rewrite the accepted point to the canonical fixed-slice form needed by the future feasible
  -- sufficient-decrease lemma.
  ext <;> simp [GeneralizedReducedGradientMethod.acceptedTrialPoint,
    GeneralizedReducedGradientMethod.trialPoint,
    GeneralizedReducedGradientMethod.trialNonbasic,
    generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialStepSize]

/-- Helper for Chapter11 Theorem 11.3.3: the recorded accepted point already carries the fixed
accepted-slice equality and equality-feasibility data needed by the later accepted-orbit
sufficient-decrease theorem. -/
private lemma acceptedTrialPointActualSliceData
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.acceptedTrialPoint k =
        ((method.acceptedTrialPoint k).1, method.trialNonbasic k (method.acceptedBacktrack k)) ∧
      method.constraint (method.acceptedTrialPoint k) = 0 := by
  refine ⟨method.acceptedTrialPoint_eq_basicCoord_trialNonbasic k, ?_⟩
  · -- The accepted point is feasible because it becomes the next iterate in the owner model.
    exact method.acceptedTrialPoint_constraint_eq_zero_of_continue hFeasibleModel hk hnext

/-- Helper for Chapter11 Theorem 11.3.3: once the next stage is also active, the accepted point
is itself inside the same closed control ball as the explicit `j = 1` first-correction segment. -/
private lemma acceptedTrialPoint_mem_controlBall_of_nextActive
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))}
    {tubeBallRadius : ℝ}
    (hTubeSegment :
      ∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
        method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube)
    (hTubeSubsetBall :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hnext2 : method.active (k + 2)) :
    method.acceptedTrialPoint k ∈ Metric.closedBall (0 :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
      tubeBallRadius := by
  have hIterateSuccInTube :
      method.iterate (k + 1) ∈ tube := by
    -- Route correction: the accepted point is controlled by the same tube only after rewriting it
    -- to the next iterate and using the later active-stage segment at parameter `t = 0`.
    simpa using
      hTubeSegment
        (k + 1)
        (method.acceptedBacktrack k)
        0
        (Nat.succ_le_succ (Nat.zero_le k))
        hnext2
        (by simp)
  have hIterateSuccBall :
      method.iterate (k + 1) ∈ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius :=
    hTubeSubsetBall hIterateSuccInTube
  -- Rewrite the accepted point to the next iterate before reading off closed-ball control.
  simpa [method.nextState_eq_acceptedTrialPoint_of_not_terminatedAtState hk hnext] using
    hIterateSuccBall

/-- Helper for Chapter11 Theorem 11.3.3: the accepted point's nonbasic-coordinate displacement
has norm exactly `acceptedTrialStepSize k * ‖g̃ₖ‖`. -/
private lemma acceptedTrialPointNonbasicGap_norm_eq_stepMul
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    ‖(method.acceptedTrialPoint k).2 - (method.iterate k).2‖ =
      method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := by
  have hAcceptedSecond :
      (method.acceptedTrialPoint k).2 =
        method.trialNonbasic k (method.acceptedBacktrack k) := by
    -- Rewrite the accepted point onto the fixed accepted slice before reading off the nonbasic
    -- coordinate.
    exact congrArg Prod.snd (method.acceptedTrialPoint_eq_basicCoord_trialNonbasic k)
  -- The Step 4 nonbasic displacement identity specializes directly to the recorded backtracking
  -- depth once the accepted point is rewritten onto that slice.
  rw [hAcceptedSecond]
  simpa [GeneralizedReducedGradientMethod.acceptedTrialStepSize] using
    method.trialNonbasic_sub_iterate_norm_eq_trialStepSize_mul
      (k := k)
      (l := method.acceptedBacktrack k)
      hk
      hnext

/-- Helper for Chapter11 Theorem 11.3.3: any sufficient-decrease theorem proved on the fixed
trial-nonbasic slice immediately specializes to the recorded accepted point. -/
private lemma acceptedTrialPointSufficientDecrease_of_feasibleSlice
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    {β : ℝ}
    (hFeasibleSliceDecrease :
      ∀ k l yB, 1 ≤ k → method.active (k + 1) →
        method.constraint (yB, method.trialNonbasic k l) = 0 →
        method.objective (yB, method.trialNonbasic k l) ≤
          method.objective (method.iterate k) -
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                β *
                ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2) :
    ∀ k, 1 ≤ k → method.active (k + 1) →
      method.objective (method.acceptedTrialPoint k) ≤
        method.objective (method.iterate k) -
          (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by
  intro k hk hnext
  rcases method.acceptedTrialPointActualSliceData hFeasibleModel hk hnext with
    ⟨hAcceptedSliceEq, hAcceptedConstraint⟩
  have hAcceptedFeasible :
      method.constraint
          ((method.acceptedTrialPoint k).1, method.trialNonbasic k (method.acceptedBacktrack k)) =
        0 := by
    -- Rewrite the accepted point onto the fixed accepted slice before invoking the slice theorem.
    rw [← hAcceptedSliceEq]
    exact hAcceptedConstraint
  have hSliceDecrease :=
    hFeasibleSliceDecrease
      k
      (method.acceptedBacktrack k)
      (method.acceptedTrialPoint k).1
      hk
      hnext
      hAcceptedFeasible
  have hAcceptedPointEq :
      ((method.acceptedTrialPoint k).1, method.trialNonbasic k (method.acceptedBacktrack k)) =
        method.acceptedTrialPoint k := hAcceptedSliceEq.symm
  -- The fixed-slice estimate already has the accepted point and accepted steplength after
  -- normalizing the stored backtracking depth.
  rw [hAcceptedPointEq] at hSliceDecrease
  simpa [GeneralizedReducedGradientMethod.acceptedTrialStepSize] using hSliceDecrease

/-- Helper for Chapter11 Theorem 11.3.3: once the compact control ball and the linear
first-correction displacement model are fixed, the explicit `j = 1` correction satisfies the
uniform quadratic constraint bound needed for the first conjunct of
`method.hasUniformFirstCorrectionEstimates`. -/
private lemma firstCorrectionConstraintQuadratic_of_closedBallControl
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hC2c : ContDiff ℝ 2 method.constraint)
    {tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))}
    {tubeBallRadius LConstraint Mdisp : ℝ}
    (hTubeSegment :
      ∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
        method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube)
    (hTubeSubsetBall :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius)
    (hLConstraintNonneg : 0 ≤ LConstraint)
    (hConstraintLipschitzRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.constraint) z‖ ≤ LConstraint)
    (hConstraintFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.constraint) z
        (fderiv ℝ (fderiv ℝ method.constraint) z))
    (hFirstCorrectionDisplacement :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.trialPoint k l 1 - method.iterate k‖ ≤
          Mdisp *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖))
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    ‖method.constraint (method.trialPoint k l 1)‖ ≤
      (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) *
        (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
          ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
  let trialPoint :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    method.trialPoint k l 1
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  let p :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    ((method.iterate k).1, method.trialNonbasic k l)
  let d := trialPoint - method.iterate k
  have hactive : method.active k :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hnext).1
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
    have hTrialPointInTube : method.trialPoint k l 1 ∈ tube := by
      simpa [trialPoint] using hTubeSegment k l 1 hk hnext (by simp)
    exact hTubeSubsetBall hTrialPointInTube
  have hIterateNorm :
      ‖(method.iterate k).1‖ ≤ tubeBallRadius := by
    have hNorm :
        ‖method.iterate k‖ ≤ tubeBallRadius := by
      simpa [Metric.mem_closedBall] using hIterateBall
    exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).1
  have hTrialNonbasicNorm :
      ‖method.trialNonbasic k l‖ ≤ tubeBallRadius := by
    have hTrialPointSecondNorm :
        ‖(method.trialPoint k l 1).2‖ ≤ tubeBallRadius := by
      have hNorm :
          ‖method.trialPoint k l 1‖ ≤ tubeBallRadius := by
        simpa [Metric.mem_closedBall] using hTrialPointBall
      exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).2
    have hTrialNonbasicEq :
        (method.trialPoint k l 1).2 = method.trialNonbasic k l := by
      simp [GeneralizedReducedGradientMethod.trialPoint,
        GeneralizedReducedGradientMethod.trialNonbasic,
        generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
        generalizedReducedGradientStageTrialNonbasic,
        generalizedReducedGradientTrialNonbasicAt,
        generalizedReducedGradientTrialStepSize]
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
        simpa [z, AffineMap.lineMap_apply_module', add_comm] using
          (convex_closedBall
            (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius).mapsTo_lineMap hIterateBall hzBall hs
      exact hConstraintLipschitzRadius _ hSegBall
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
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1, method.trialNonbasic k l)‖ ≤
        LConstraint * τ ^ (2 : ℕ) := by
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
        exact hConstraintLipschitzRadius _ hSegBall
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
        method.constraint (method.iterate k) = 0 := by
      exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)
    have hSliceLinear :
        fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k) =
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) := by
      have hUncurryConstraint :
          Function.uncurry (fun xB xN ↦ method.constraint (xB, xN)) = method.constraint := by
        funext q
        cases q
        rfl
      have hSplit :
          p - method.iterate k =
            (0, method.trialNonbasic k l - (method.iterate k).2) := by
        ext <;> simp [p]
      rw [hSplit]
      calc
        fderiv ℝ method.constraint (method.iterate k)
            (0, method.trialNonbasic k l - (method.iterate k).2) =
          fderiv ℝ
              (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
                method.constraint (yB, (method.iterate k).2))
              (method.iterate k).1
              0 +
            fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (method.trialNonbasic k l - (method.iterate k).2) := by
              simpa [hUncurryConstraint] using
                (uncurryConstraintFDeriv_apply_eq_sum
                  (fun xB xN ↦ method.constraint (xB, xN))
                  (method.iterate k).1
                  (method.iterate k).2
                  0
                  (method.trialNonbasic k l - (method.iterate k).2)
                  hc)
        _ =
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) := by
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
          (by
            intro z hz
            exact
              isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
                Set.univ
                method.constraint
                isOpen_univ
                (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffOn
                (by simpa using hz))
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
      simp [GeneralizedReducedGradientMethod.trialNonbasic,
        generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
        generalizedReducedGradientTrialStepSize, Prod.norm_def, norm_smul,
        Real.norm_eq_abs, hAbsInitial, hTauNonneg]
    calc
      ‖fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1, method.trialNonbasic k l)‖ =
        ‖method.constraint p - method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k)‖ := by
          let sliceResidual :
              EuclideanSpace ℝ (Fin basicDim) :=
            fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (method.trialNonbasic k l - (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1, method.trialNonbasic k l)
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
  have hConstraintBound :=
    firstCorrectionConstraintNorm_le_of_fderivDeviation_and_trialResidual
      method
      hFeasibleModel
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


/-- Helper for Chapter11 Theorem 11.3.3: the compact first-correction tube and multiplier bound
are the owner-level side condition from which the theorem-local first-correction analytic package
is derived. -/
private lemma trialNonbasicConstraintResidualQuadratic_of_tailControlData
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hC2c : ContDiff ℝ 2 method.constraint)
    {tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))}
    {tubeBallRadius LConstraint : ℝ}
    (hTubeSegment :
      ∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
        method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube)
    (hTubeSubsetBall :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius)
    (hLConstraintNonneg : 0 ≤ LConstraint)
    (hConstraintLipschitzRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.constraint) z‖ ≤ LConstraint)
    (hConstraintFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.constraint) z
        (fderiv ℝ (fderiv ℝ method.constraint) z)) :
    ∀ k l, 1 ≤ k → method.active (k + 1) →
      ‖fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint
            ((method.iterate k).1, method.trialNonbasic k l)‖ ≤
        LConstraint *
          (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
  intro k l hk hnext
  let p :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    ((method.iterate k).1, method.trialNonbasic k l)
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  have hactive : method.active k :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hnext).1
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
      method.trialPoint k l 1 ∈ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius := by
    have hTrialPointInTube : method.trialPoint k l 1 ∈ tube := by
      simpa using hTubeSegment k l 1 hk hnext (by simp)
    exact hTubeSubsetBall hTrialPointInTube
  have hIterateNorm :
      ‖(method.iterate k).1‖ ≤ tubeBallRadius := by
    have hNorm :
        ‖method.iterate k‖ ≤ tubeBallRadius := by
      simpa [Metric.mem_closedBall] using hIterateBall
    exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).1
  have hTrialNonbasicNorm :
      ‖method.trialNonbasic k l‖ ≤ tubeBallRadius := by
    have hTrialPointSecondNorm :
        ‖(method.trialPoint k l 1).2‖ ≤ tubeBallRadius := by
      have hNorm :
          ‖method.trialPoint k l 1‖ ≤ tubeBallRadius := by
        simpa [Metric.mem_closedBall] using hTrialPointBall
      exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).2
    have hTrialNonbasicEq :
        (method.trialPoint k l 1).2 = method.trialNonbasic k l := by
      simp [GeneralizedReducedGradientMethod.trialPoint,
        GeneralizedReducedGradientMethod.trialNonbasic,
        generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
        generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasicAt,
        generalizedReducedGradientTrialStepSize]
    exact hTrialNonbasicEq ▸ hTrialPointSecondNorm
  have hpBall :
      p ∈ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius := by
    have hpNorm : ‖p‖ ≤ tubeBallRadius := by
      dsimp [p]
      simpa [Prod.norm_def] using max_le hIterateNorm hTrialNonbasicNorm
    simpa [Metric.mem_closedBall] using hpNorm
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
      -- The fixed-basic slice segment sits inside the same closed control ball.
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
      exact hConstraintLipschitzRadius _ hSegBall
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
      method.constraint (method.iterate k) = 0 := by
    exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)
  have hSliceLinear :
      fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k) =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) := by
    have hUncurryConstraint :
        Function.uncurry (fun xB xN ↦ method.constraint (xB, xN)) = method.constraint := by
      funext q
      cases q
      rfl
    have hSplit :
        p - method.iterate k =
          (0, method.trialNonbasic k l - (method.iterate k).2) := by
      ext <;> simp [p]
    rw [hSplit]
    calc
      fderiv ℝ method.constraint (method.iterate k)
          (0, method.trialNonbasic k l - (method.iterate k).2) =
        fderiv ℝ
            (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
              method.constraint (yB, (method.iterate k).2))
            (method.iterate k).1
            0 +
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) := by
            simpa [hUncurryConstraint] using
              (uncurryConstraintFDeriv_apply_eq_sum
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                0
                (method.trialNonbasic k l - (method.iterate k).2)
                hc)
      _ =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) := by
              simp
  have hRemainder :
      ‖method.constraint p - method.constraint (method.iterate k) -
          fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k)‖ ≤
        (LConstraint * ‖p - method.iterate k‖) * ‖p - method.iterate k‖ := by
    -- Apply the frozen-slice Taylor remainder theorem on the closed control ball.
    exact
      norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
        method.constraint
        (fun z ↦ fderiv ℝ method.constraint z)
        convex_univ
        (by
          intro z hz
          exact
            isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
              Set.univ
              method.constraint
              isOpen_univ
              (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffOn
              (by simpa using hz))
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
    simp [GeneralizedReducedGradientMethod.trialNonbasic,
      generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
      generalizedReducedGradientTrialStepSize, Prod.norm_def, norm_smul, Real.norm_eq_abs,
      hAbsInitial, hTauNonneg]
  calc
    ‖fderiv ℝ
          (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
            method.constraint ((method.iterate k).1, yN))
          (method.iterate k).2
          (method.trialNonbasic k l - (method.iterate k).2) -
        method.constraint
          ((method.iterate k).1, method.trialNonbasic k l)‖ =
      ‖method.constraint p - method.constraint (method.iterate k) -
          fderiv ℝ method.constraint (method.iterate k) (p - method.iterate k)‖ := by
        let sliceResidual :
            EuclideanSpace ℝ (Fin basicDim) :=
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l)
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

/-- Helper for Chapter11 Theorem 11.3.3: once the compact control ball and the linear
first-correction displacement model are fixed, the explicit `j = 1` correction satisfies the
uniform quadratic objective upper bound needed for the second conjunct of
`method.hasUniformFirstCorrectionEstimates`. -/
private lemma firstCorrectionObjectiveQuadratic_of_tailControlData
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    {tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))}
    {tubeBallRadius LConstraint LObjective Mdisp CAB Mmult : ℝ}
    (hTubeSegment :
      ∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
        method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube)
    (hTubeSubsetBall :
      tube ⊆ Metric.closedBall (0 :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
        tubeBallRadius)
    (hLConstraintNonneg : 0 ≤ LConstraint)
    (hLObjectiveNonneg : 0 ≤ LObjective)
    (hConstraintLipschitzRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.constraint) z‖ ≤ LConstraint)
    (hObjectiveLipschitzRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.objective) z‖ ≤ LObjective)
    (hConstraintFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.constraint) z
        (fderiv ℝ (fderiv ℝ method.constraint) z))
    (hObjectiveFDerivGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
        (fderiv ℝ method.objective) z
        (fderiv ℝ (fderiv ℝ method.objective) z))
    (hFirstCorrectionDisplacement :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.trialPoint k l 1 - method.iterate k‖ ≤
          Mdisp *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖))
    (hMmultPos : 0 < Mmult)
    (hMultiplierBound :
      ∀ k, 1 ≤ k → method.active (k + 1) → ‖method.multiplier k‖ ≤ Mmult) :
    ∀ k l, 1 ≤ k → method.active (k + 1) →
      let trialPoint :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
        method.trialPoint k l 1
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
    method.trialPoint k l 1
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  let d := trialPoint - method.iterate k
  have hactive : method.active k :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hnext).1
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
    have hTrialPointInTube : method.trialPoint k l 1 ∈ tube := by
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
      exact hObjectiveLipschitzRadius _ hSegBall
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
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l))‖ ≤
        Mmult * (LConstraint * τ ^ (2 : Nat)) := by
    -- Route correction: reuse the extracted frozen-slice Step 4 residual instead of replaying
    -- the same Taylor argument inside the objective branch.
    calc
      ‖inner ℝ (method.multiplier k)
          (fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l))‖ ≤
        ‖method.multiplier k‖ *
          ‖fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              (method.trialNonbasic k l - (method.iterate k).2) -
            method.constraint
              ((method.iterate k).1, method.trialNonbasic k l)‖ := by
          exact firstCorrectionMultiplierResidual_le_multiplierNorm_mul method k l
      _ ≤
          Mmult *
            ‖fderiv ℝ
                (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                  method.constraint ((method.iterate k).1, yN))
                (method.iterate k).2
                (method.trialNonbasic k l - (method.iterate k).2) -
              method.constraint
                ((method.iterate k).1, method.trialNonbasic k l)‖ := by
          exact
            mul_le_mul_of_nonneg_right
              (hMultiplierBound k hk hnext)
              (norm_nonneg _)
      _ ≤ Mmult * (LConstraint * τ ^ (2 : Nat)) := by
          exact
            mul_le_mul_of_nonneg_left
              (trialNonbasicConstraintResidualQuadratic_of_tailControlData
                method
                hFeasibleModel
                hC2c
                hTubeSegment
                hTubeSubsetBall
                hLConstraintNonneg
                hConstraintLipschitzRadius
                hConstraintFDerivGateaux
                k
                l
                hk
                hnext)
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
  -- Combine the objective Taylor remainder with the shared frozen-slice residual bound.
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

/-- Helper for Chapter11 Theorem 11.3.3: for an exact-feasible point on the fixed Step 4
nonbasic slice, the gap from the explicit first correction is already governed by one full-space
constraint Taylor remainder together with the frozen Step 4 residual isolated earlier. -/
private lemma acceptedSliceBasicLinearizedGap_eq_fullConstraintRemainder
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hC2c : ContDiff ℝ 2 method.constraint)
    {k l : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    {yB : EuclideanSpace ℝ (Fin basicDim)}
    (hFeasible : method.constraint (yB, method.trialNonbasic k l) = 0) :
    Matrix.toEuclideanLin (method.basicJacobian k).transpose
        (yB - (method.trialPoint k l 1).1) =
      - (method.constraint (yB, method.trialNonbasic k l) -
            method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k)
              ((yB, method.trialNonbasic k l) - method.iterate k)) -
        (fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint ((method.iterate k).1, method.trialNonbasic k l)) := by
  let q :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    (yB, method.trialNonbasic k l)
  let p1 :
      EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
    method.trialPoint k l 1
  let gapB : EuclideanSpace ℝ (Fin basicDim) := yB - (method.trialPoint k l 1).1
  have hactive : method.active k :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hnext).1
  have hcAll : Differentiable ℝ method.constraint :=
    (hC2c.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiable (by norm_num)
  have hc : DifferentiableAt ℝ method.constraint (method.iterate k) := hcAll (method.iterate k)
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
    ⟨_, _, _, _, hBasicJacobian, _, _, _⟩
  have hUncurryConstraint :
      Function.uncurry (fun xB xN ↦ method.constraint (xB, xN)) = method.constraint := by
    funext p
    cases p
    rfl
  have hGapSplit :
      q - p1 = (gapB, 0) := by
    ext <;> simp [q, p1, gapB, GeneralizedReducedGradientMethod.trialPoint,
      GeneralizedReducedGradientMethod.trialBasic, GeneralizedReducedGradientMethod.trialNonbasic,
      generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
      generalizedReducedGradientStageTrialBasic, generalizedReducedGradientTrialBasicAt,
      generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasicAt,
      generalizedReducedGradientTrialStepSize]
  have hBasicOnly :
      fderiv ℝ method.constraint (method.iterate k) (q - p1) =
        Matrix.toEuclideanLin (method.basicJacobian k).transpose gapB := by
    -- The accepted-slice gap has zero nonbasic component, so only the Step 2 basic block acts.
    rw [hGapSplit]
    calc
      fderiv ℝ method.constraint (method.iterate k) (gapB, 0) =
        fderiv ℝ
            (fun yB : EuclideanSpace ℝ (Fin basicDim) ↦
              method.constraint (yB, (method.iterate k).2))
            (method.iterate k).1
            gapB +
          fderiv ℝ
              (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
                method.constraint ((method.iterate k).1, yN))
              (method.iterate k).2
              0 := by
              simpa [hUncurryConstraint] using
                (uncurryConstraintFDeriv_apply_eq_sum
                  (fun xB xN ↦ method.constraint (xB, xN))
                  (method.iterate k).1
                  (method.iterate k).2
                  gapB
                  0
                  hc)
      _ =
        Matrix.toEuclideanLin
          (constraintJacobianB
            (fun xB xN ↦ method.constraint (xB, xN))
            (method.iterate k).1
            (method.iterate k).2)
          gapB := by
            simpa [gapB] using
              (constraintJacobianB_apply
                (fun xB xN ↦ method.constraint (xB, xN))
                (method.iterate k).1
                (method.iterate k).2
                gapB).symm
      _ = Matrix.toEuclideanLin (method.basicJacobian k).transpose gapB := by
            rw [hBasicJacobian, Matrix.transpose_transpose]
  have hSub :
      q - p1 = (q - method.iterate k) - (p1 - method.iterate k) := by
    dsimp [q, p1]
    abel_nf
  have hTrialResidual :
      fderiv ℝ method.constraint (method.iterate k) (p1 - method.iterate k) =
        fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint ((method.iterate k).1, method.trialNonbasic k l) := by
    -- Reuse the frozen-slice first-correction identity instead of replaying the Step 2 algebra.
    simpa [p1] using
      firstCorrectionConstraintFDeriv_eq_trialResidual method hk hactive hc
  have hIterateConstraint :
      method.constraint (method.iterate k) = 0 := by
    -- Continue-stage iterates are feasible in the owner model, hence satisfy the equality
    -- constraint exactly.
    exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)
  have hAcceptedLinearPart :
      fderiv ℝ method.constraint (method.iterate k) (q - method.iterate k) =
        - (method.constraint (yB, method.trialNonbasic k l) -
            method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k)
              ((yB, method.trialNonbasic k l) - method.iterate k)) := by
    -- Exact feasibility of `q` turns the derivative term into the negative full-space remainder.
    dsimp [q]
    rw [hFeasible, hIterateConstraint]
    abel
  -- Route correction: the accepted-slice bridge is reduced to one exact derivative identity
  -- before any quantitative Taylor bounds are applied.
  calc
    Matrix.toEuclideanLin (method.basicJacobian k).transpose gapB =
      fderiv ℝ method.constraint (method.iterate k) (q - p1) := by
        rw [hBasicOnly]
    _ =
      fderiv ℝ method.constraint (method.iterate k) (q - method.iterate k) -
        fderiv ℝ method.constraint (method.iterate k) (p1 - method.iterate k) := by
          rw [hSub]
          exact
            (fderiv ℝ method.constraint (method.iterate k)).map_sub
              (q - method.iterate k)
              (p1 - method.iterate k)
    _ =
      - (method.constraint (yB, method.trialNonbasic k l) -
            method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k)
              ((yB, method.trialNonbasic k l) - method.iterate k)) -
        fderiv ℝ method.constraint (method.iterate k) (p1 - method.iterate k) := by
          exact
            congrArg
              (fun z ↦
                z - fderiv ℝ method.constraint (method.iterate k) (p1 - method.iterate k))
              hAcceptedLinearPart
    _ =
      - (method.constraint (yB, method.trialNonbasic k l) -
            method.constraint (method.iterate k) -
            fderiv ℝ method.constraint (method.iterate k)
              ((yB, method.trialNonbasic k l) - method.iterate k)) -
        (fderiv ℝ
            (fun yN : EuclideanSpace ℝ (Fin nonbasicDim) ↦
              method.constraint ((method.iterate k).1, yN))
            (method.iterate k).2
            (method.trialNonbasic k l - (method.iterate k).2) -
          method.constraint ((method.iterate k).1, method.trialNonbasic k l)) := by
            rw [hTrialResidual]
  -- The calc chain already matches the statement after spelling the basic gap as `gapB`.


/-- Helper for Chapter11 Theorem 11.3.3: the compact tail-control hypothesis yields one
closed-ball Taylor package for the explicit `j = 1` first correction, together with the retained
uniform Step 2 inverse-block bound needed later on the accepted slice. -/
private lemma firstCorrectionClosedBallControl_of_tailControl
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasBoundedCorrectionTube) :
    ∃ tube : Set (EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)),
      ∃ tubeBallRadius LConstraint LObjective Mdisp CAB Mmult : ℝ,
        (∀ k l t, 1 ≤ k → method.active (k + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
          method.iterate k + t • (method.trialPoint k l 1 - method.iterate k) ∈ tube) ∧
        tube ⊆ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius ∧
        0 ≤ LConstraint ∧
        0 ≤ LObjective ∧
        (∀ z ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius,
          ‖fderiv ℝ (fderiv ℝ method.constraint) z‖ ≤ LConstraint) ∧
        (∀ z ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius,
          ‖fderiv ℝ (fderiv ℝ method.objective) z‖ ≤ LObjective) ∧
        (∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
          (fderiv ℝ method.constraint) z
          (fderiv ℝ (fderiv ℝ method.constraint) z)) ∧
        (∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ
          (fderiv ℝ method.objective) z
          (fderiv ℝ (fderiv ℝ method.objective) z)) ∧
        (∀ k l, 1 ≤ k → method.active (k + 1) →
          ‖method.trialPoint k l 1 - method.iterate k‖ ≤
            Mdisp *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖)) ∧
        0 ≤ CAB ∧
        (∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.basicJacobian k)⁻¹‖ ≤ CAB) ∧
        0 < Mmult ∧
        (∀ k, 1 ≤ k → method.active (k + 1) → ‖method.multiplier k‖ ≤ Mmult) := by
  rcases hTailControl with
    ⟨tube, hTubeCompact, Mmult, hMmultPos, hTubeSegment, hMultiplierBound⟩
  rcases hBoundedInverse with ⟨CAB, hCABnonneg, hCABBound⟩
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
  have hConstraintRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ method.constraint z‖ ≤ BConstraint := hBConstraintBound
  have hConstraintLipschitzRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.constraint) z‖ ≤ LConstraint := hLConstraintBound
  have hObjectiveLipschitzRadius :
      ∀ z ∈ Metric.closedBall (0 :
          EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
          tubeBallRadius,
        ‖fderiv ℝ (fderiv ℝ method.objective) z‖ ≤ LObjective := hLObjectiveBound
  have hConstraintGateaux :
      ∀ z ∈ Set.univ, IsGateauxDerivativeWithinAt ℝ Set.univ method.constraint z
        (fderiv ℝ method.constraint z) := by
    intro z hz
    -- The full constraint map carries the Chapter 1 Gateaux owner on the ambient product space.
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
    -- The derivative field of the constraint map satisfies the same Chapter 1 Gateaux interface.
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
    -- The same derivative-field interface is available for the objective derivative.
    exact
      isGateauxDerivativeWithinAt_fderiv_of_contDiffOn
        Set.univ
        (fderiv ℝ method.objective)
        isOpen_univ
        hObjectiveFDerivC1
        (by simpa using hz)
  have hTrialResidualLinear :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint ((method.iterate k).1, method.trialNonbasic k l)‖ ≤
          BConstraint *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) := by
    intro k l hk hnext
    let p :
        EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
      ((method.iterate k).1, method.trialNonbasic k l)
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hactive : method.active k :=
      ((method.active_succ_iff_not_terminatedAt hk).1 hnext).1
    have hIterateConstraint :
        method.constraint (method.iterate k) = 0 := by
      -- Continue-stage iterates stay equality-feasible under the owner modeling bridge.
      exact hFeasibleModel (method.iterate_mem_feasibleSet k hk hactive)
    have hbound :
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ method.constraint (method.iterate k + t • (p - method.iterate k))‖ ≤
            BConstraint := by
      intro t ht
      have hIterateBall :
          method.iterate k ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        have hIterateInTube : method.iterate k ∈ tube := by
          simpa using hTubeSegment k l 0 hk hnext (by simp)
        exact hTubeSubsetBall hIterateInTube
      have hTrialPointBall :
          method.trialPoint k l 1 ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        have hTrialPointInTube : method.trialPoint k l 1 ∈ tube := by
          simpa using hTubeSegment k l 1 hk hnext (by simp)
        exact hTubeSubsetBall hTrialPointInTube
      have hIterateNorm :
          ‖(method.iterate k).1‖ ≤ tubeBallRadius := by
        have hNorm :
            ‖method.iterate k‖ ≤ tubeBallRadius := by
          simpa [Metric.mem_closedBall] using hIterateBall
        exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).1
      have hTrialNonbasicNorm :
          ‖method.trialNonbasic k l‖ ≤ tubeBallRadius := by
        have hTrialPointSecondNorm :
            ‖(method.trialPoint k l 1).2‖ ≤ tubeBallRadius := by
          have hNorm :
              ‖method.trialPoint k l 1‖ ≤ tubeBallRadius := by
            simpa [Metric.mem_closedBall] using hTrialPointBall
          exact (max_le_iff.mp (by simpa [Prod.norm_def] using hNorm)).2
        have hTrialNonbasicEq :
            (method.trialPoint k l 1).2 = method.trialNonbasic k l := by
          simp [GeneralizedReducedGradientMethod.trialPoint,
            GeneralizedReducedGradientMethod.trialNonbasic,
            generalizedReducedGradientStageTrialPoint, generalizedReducedGradientTrialPoint,
            generalizedReducedGradientStageTrialNonbasic,
            generalizedReducedGradientTrialNonbasicAt,
            generalizedReducedGradientTrialStepSize]
        exact hTrialNonbasicEq ▸ hTrialPointSecondNorm
      have hpBall :
          p ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        have hpNorm : ‖p‖ ≤ tubeBallRadius := by
          dsimp [p]
          simpa [Prod.norm_def] using max_le hIterateNorm hTrialNonbasicNorm
        simpa [Metric.mem_closedBall] using hpNorm
      have hSegBall :
          method.iterate k + t • (p - method.iterate k) ∈ Metric.closedBall (0 :
            EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius := by
        -- The whole segment from the iterate to the frozen Step 4 slice point stays in the ball.
        simpa [AffineMap.lineMap_apply_module', add_comm] using
          (convex_closedBall
            (0 :
              EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim))
            tubeBallRadius).mapsTo_lineMap hIterateBall hpBall ht
      exact hConstraintRadius _ hSegBall
    have hValueDiff :
        ‖method.constraint p - method.constraint (method.iterate k)‖ ≤
          BConstraint * ‖p - method.iterate k‖ := by
      -- A uniform derivative bound on the Step 4 slice gives the linear residual estimate.
      exact
        norm_image_sub_le_of_segment_fderiv_bound
          method.constraint
          (fun z ↦ fderiv ℝ method.constraint z)
          convex_univ
          hConstraintGateaux
          (by simp)
          hbound
          (by simp)
    have hStepNonneg :
        0 ≤ generalizedReducedGradientTrialStepSize (method.initialStepSize k) l := by
      exact div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _)
    have hpDispNorm :
        ‖p - method.iterate k‖ = τ := by
      -- The frozen Step 4 slice point differs only in the nonbasic coordinate, with norm `τ`.
      dsimp [p, τ]
      have hProdNonneg :
          0 ≤ generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ := by
        exact mul_nonneg hStepNonneg (norm_nonneg _)
      have hAbsInitial :
          |method.initialStepSize k| = method.initialStepSize k := by
        exact abs_of_pos (method.initialStepSize_pos k hk hnext)
      simp [GeneralizedReducedGradientMethod.trialNonbasic,
        generalizedReducedGradientStageTrialNonbasic, generalizedReducedGradientTrialNonbasic,
        generalizedReducedGradientTrialStepSize, Prod.norm_def, norm_smul, Real.norm_eq_abs,
        hAbsInitial]
      exact hProdNonneg
    calc
        ‖method.constraint ((method.iterate k).1, method.trialNonbasic k l)‖ =
            ‖method.constraint p - method.constraint (method.iterate k)‖ := by
              rw [hIterateConstraint]
              simp [p]
        _ ≤ BConstraint * ‖p - method.iterate k‖ := hValueDiff
        _ = BConstraint * τ := by rw [hpDispNorm]
  have hInverseBound :
      ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.basicJacobian k)⁻¹‖ ≤ CAB := by
    intro k hk hnext
    -- Re-express the run-level inverse bound in the active-stage interface used by the
    -- first-correction displacement package.
    exact hCABBound k hk (((method.active_succ_iff_not_terminatedAt hk).1 hnext).1)
  rcases
      firstCorrectionDisplacementLinearModel
        method
        hCABnonneg
        hInverseBound
        hTrialResidualLinear with
    ⟨Mdisp, hMdispPos, hFirstCorrectionDisplacement⟩
  exact
    ⟨tube, tubeBallRadius, LConstraint, LObjective, Mdisp, CAB, Mmult,
      hTubeSegment, hTubeSubsetBall, hLConstraintNonneg, hLObjectiveNonneg,
      hConstraintLipschitzRadius, hObjectiveLipschitzRadius,
      hConstraintFDerivGateaux, hObjectiveFDerivGateaux,
      hFirstCorrectionDisplacement, hCABnonneg, hInverseBound, hMmultPos, hMultiplierBound⟩

/-- Helper for Chapter11 Theorem 11.3.3: the closed-ball Taylor package yields uniform residual
and objective acceptance thresholds for the explicit `j = 1` first correction. -/
private lemma uniformFirstCorrectionAcceptanceThresholds_of_tailControl
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasBoundedCorrectionTube) :
    ∃ ηResidual ∈ Set.Ioi (0 : ℝ),
      ∃ ηObjective ∈ Set.Ioi (0 : ℝ),
        (∀ k l, 1 ≤ k → method.active (k + 1) →
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ≤
            ηResidual →
          generalizedReducedGradientResidualAccepts
              method.constraint
              method.εBar
              method.trialBasic
              method.trialNonbasic
              k
              l
              1) ∧
        (∀ k l, 1 ≤ k → method.active (k + 1) →
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
            ηObjective →
          generalizedReducedGradientObjectiveAccepts
              method.objective
              method.iterate
              method.trialBasic
              method.trialNonbasic
              k
              l
              1) := by
  rcases
      firstCorrectionClosedBallControl_of_tailControl
        method
        hC2f
        hC2c
        hFeasibleModel
        hBoundedInverse
        hTailControl with
    ⟨tube, tubeBallRadius, LConstraint, LObjective, Mdisp, CAB, Mmult,
      hTubeSegment, hTubeSubsetBall, hLConstraintNonneg, hLObjectiveNonneg,
      hConstraintLipschitzRadius, hObjectiveLipschitzRadius,
      hConstraintFDerivGateaux, hObjectiveFDerivGateaux,
      hFirstCorrectionDisplacement, hCABnonneg, hInverseBound, hMmultPos, hMultiplierBound⟩
  let KConstraint : ℝ := max (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) 1
  let KObjective : ℝ := max (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) 1
  have hKConstraintPos : KConstraint ∈ Set.Ioi (0 : ℝ) := by
    -- Keep one positive constraint-model constant ready for the quadratic package.
    dsimp [KConstraint]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
  have hKObjectivePos : KObjective ∈ Set.Ioi (0 : ℝ) := by
    -- Keep one positive objective-model constant ready for the quadratic package.
    dsimp [KObjective]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
  have hConstraintBound :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint (method.trialPoint k l 1)‖ ≤
          KConstraint *
            (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
    intro k l hk hnext
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hConstraintQuadratic :=
      firstCorrectionConstraintQuadratic_of_closedBallControl
        method
        hFeasibleModel
        hC2c
        hTubeSegment
        hTubeSubsetBall
        hLConstraintNonneg
        hConstraintLipschitzRadius
        hConstraintFDerivGateaux
        hFirstCorrectionDisplacement
        (k := k)
        (l := l)
        hk
        hnext
    -- Route correction: the residual threshold uses only the explicit first-correction quadratic
    -- bound supported by the closed-ball package.
    calc
      ‖method.constraint (method.trialPoint k l 1)‖ ≤
        (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) * τ ^ (2 : ℕ) := by
          simpa [τ] using hConstraintQuadratic
      _ ≤ KConstraint * τ ^ (2 : ℕ) := by
          dsimp [KConstraint]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hObjectiveUpper :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        method.objective (method.trialPoint k l 1) ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : ℕ) +
            KObjective *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
    intro k l hk hnext
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hObjectiveQuadratic :=
      firstCorrectionObjectiveQuadratic_of_tailControlData
        method
        hFeasibleModel
        hC2f
        hC2c
        (CAB := CAB)
        hTubeSegment
        hTubeSubsetBall
        hLConstraintNonneg
        hLObjectiveNonneg
        hConstraintLipschitzRadius
        hObjectiveLipschitzRadius
        hConstraintFDerivGateaux
        hObjectiveFDerivGateaux
        hFirstCorrectionDisplacement
        hMmultPos
        hMultiplierBound
        k
        l
        hk
        hnext
    -- Route correction: the objective threshold is extracted directly from the explicit `j = 1`
    -- upper model; the accepted-point transport is handled later.
    calc
      method.objective (method.trialPoint k l 1) ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : ℕ) +
          (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) * τ ^ (2 : ℕ) := by
            simpa [τ] using hObjectiveQuadratic
      _ ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : ℕ) +
          KObjective * τ ^ (2 : ℕ) := by
            have hCoeffScaled :
                (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) * τ ^ (2 : ℕ) ≤
                  KObjective * τ ^ (2 : ℕ) := by
              dsimp [KObjective]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            have hPrefix :=
              add_le_add_left
                hCoeffScaled
                (method.objective (method.iterate k) -
                  generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                    ‖method.reducedGradient k‖ ^ (2 : ℕ))
            simpa [add_assoc, add_left_comm, add_comm] using hPrefix
  let ηResidual : ℝ := min 1 (method.εBar / KConstraint)
  have hηResidualPos : ηResidual ∈ Set.Ioi (0 : ℝ) := by
    -- Pick a positive residual threshold dominated by both `1` and the tolerance ratio
    -- `ε̄ / KConstraint`.
    dsimp [ηResidual]
    exact lt_min zero_lt_one (div_pos method.epsilonBar_pos hKConstraintPos)
  have hResidual :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          ηResidual →
        generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            1 := by
    intro k l hk hnext hSmall
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hτnonneg : 0 ≤ τ := by
      dsimp [τ]
      exact mul_nonneg
        (div_nonneg (method.initialStepSize_pos k hk hnext).le (pow_nonneg (by norm_num) _))
        (norm_nonneg _)
    have hτsq_le_η : τ ^ (2 : Nat) ≤ ηResidual := by
      have hη_le_one : ηResidual ≤ 1 := min_le_left _ _
      have hτ_le_one : τ ≤ 1 := le_trans (by simpa [τ] using hSmall) hη_le_one
      nlinarith
    have hKη_le_eps : KConstraint * ηResidual ≤ method.εBar := by
      have hη_le_ratio : ηResidual ≤ method.εBar / KConstraint := min_le_right _ _
      have hKη_le_ratio : KConstraint * ηResidual ≤ KConstraint * (method.εBar / KConstraint) := by
        exact mul_le_mul_of_nonneg_left hη_le_ratio hKConstraintPos.le
      calc
        KConstraint * ηResidual ≤ KConstraint * (method.εBar / KConstraint) := hKη_le_ratio
        _ = method.εBar := by
          calc
            KConstraint * (method.εBar / KConstraint) = (KConstraint / KConstraint) * method.εBar := by ring
            _ = 1 * method.εBar := by rw [div_self (ne_of_gt hKConstraintPos)]
            _ = method.εBar := by ring
    have hKτsq_le_eps : KConstraint * τ ^ (2 : Nat) ≤ method.εBar := by
      exact le_trans
        (mul_le_mul_of_nonneg_left hτsq_le_η hKConstraintPos.le)
        hKη_le_eps
    have hBoundAtK := hConstraintBound k l hk hnext
    simpa [GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
      GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientResidualAccepts,
      generalizedReducedGradientTrialPoint, generalizedReducedGradientStageTrialPoint, τ] using
      le_trans hBoundAtK hKτsq_le_eps
  let ηObjective : ℝ := (1 / 2) / KObjective
  have hηObjectivePos : ηObjective ∈ Set.Ioi (0 : ℝ) := by
    -- Choose an objective threshold making the quadratic remainder strictly smaller than half of
    -- the linear decrease term.
    dsimp [ηObjective]
    exact div_pos (show (0 : ℝ) < 1 / 2 by norm_num) hKObjectivePos
  have hObjective :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          ηObjective →
        generalizedReducedGradientObjectiveAccepts
            method.objective
            method.iterate
            method.trialBasic
            method.trialNonbasic
            k
            l
            1 := by
    intro k l hk hnext hAlphaSmall
    let α : ℝ := generalizedReducedGradientTrialStepSize (method.initialStepSize k) l
    let g : ℝ := ‖method.reducedGradient k‖
    have hAlphaPos : 0 < α := by
      dsimp [α]
      exact div_pos (method.initialStepSize_pos k hk hnext) (pow_pos (by norm_num) _)
    have hGradPos : 0 < g := by
      have hContinue := (method.active_succ_iff_not_terminatedAt hk).1 hnext
      have hNotTerminated :
          ¬ ‖method.reducedGradient k‖ ≤ method.ε := by
        simpa [GeneralizedReducedGradientMethod.terminatedAt] using hContinue.2
      by_contra hNotPos
      have hNormLeZero : ‖method.reducedGradient k‖ ≤ 0 := le_of_not_gt hNotPos
      have hNormEqZero : ‖method.reducedGradient k‖ = 0 :=
        le_antisymm hNormLeZero (norm_nonneg _)
      have hTerminated : ‖method.reducedGradient k‖ ≤ method.ε := by
        rw [hNormEqZero]
        exact method.epsilon_nonneg
      exact hNotTerminated hTerminated
    have hCoeff : KObjective * α ≤ 1 / 2 := by
      have hKmul : KObjective * α ≤ KObjective * ηObjective := by
        exact mul_le_mul_of_nonneg_left hAlphaSmall hKObjectivePos.le
      calc
        KObjective * α ≤ KObjective * ηObjective := hKmul
        _ = 1 / 2 := by
          calc
            KObjective * ηObjective = KObjective * ((1 / 2) / KObjective) := by rfl
            _ = (KObjective / KObjective) * (1 / 2) := by ring
            _ = 1 * (1 / 2) := by rw [div_self (ne_of_gt hKObjectivePos)]
            _ = 1 / 2 := by ring
    have hRemainderLe :
        KObjective * (α * g)^2 ≤ (α * g ^ (2 : Nat)) / 2 := by
      calc
        KObjective * (α * g)^2 = (KObjective * α) * (α * g ^ (2 : Nat)) := by ring
        _ ≤ (1 / 2) * (α * g ^ (2 : Nat)) := by
          gcongr
        _ = (α * g ^ (2 : Nat)) / 2 := by ring
    have hUpperAtK := hObjectiveUpper k l hk hnext
    have hPositiveDrop : 0 < (α * g ^ (2 : Nat)) / 2 := by
      have hgSqPos : 0 < g ^ (2 : Nat) := pow_pos hGradPos _
      positivity
    have hDecreaseHalf :
        method.objective (method.trialPoint k l 1) ≤
          method.objective (method.iterate k) - (α * g ^ (2 : Nat)) / 2 := by
      calc
        method.objective (method.trialPoint k l 1) ≤
          method.objective (method.iterate k) - α * g ^ (2 : Nat) + KObjective * (α * g)^2 := by
            simpa [α, g] using hUpperAtK
        _ ≤ method.objective (method.iterate k) - α * g ^ (2 : Nat) + (α * g ^ (2 : Nat)) / 2 := by
            linarith [hRemainderLe]
        _ = method.objective (method.iterate k) - (α * g ^ (2 : Nat)) / 2 := by ring
    have hLt :
        method.objective (method.trialPoint k l 1) <
          method.objective (method.iterate k) := by
      have hUpperLt :
          method.objective (method.iterate k) - (α * g ^ (2 : Nat)) / 2 <
            method.objective (method.iterate k) := by
        linarith
      exact lt_of_le_of_lt hDecreaseHalf hUpperLt
    simpa [GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
      GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientObjectiveAccepts,
      generalizedReducedGradientTrialPoint, generalizedReducedGradientStageTrialPoint] using
      hLt
  exact ⟨ηResidual, hηResidualPos, ηObjective, hηObjectivePos, hResidual, hObjective⟩

/-- Helper for Chapter11 Theorem 11.3.3: the compact tail-control hypothesis repackages the
closed-ball Taylor estimates for the explicit `j = 1` first correction into the owner-level
analytic package `method.hasUniformFirstCorrectionEstimates`. -/
private lemma hasUniformFirstCorrectionEstimates_of_tailControl
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasBoundedCorrectionTube) :
    method.hasUniformFirstCorrectionEstimates := by
  rcases
      firstCorrectionClosedBallControl_of_tailControl
        method
        hC2f
        hC2c
        hFeasibleModel
        hBoundedInverse
        hTailControl with
    ⟨tube, tubeBallRadius, LConstraint, LObjective, Mdisp, CAB, Mmult,
      hTubeSegment, hTubeSubsetBall, hLConstraintNonneg, hLObjectiveNonneg,
      hConstraintLipschitzRadius, hObjectiveLipschitzRadius,
      hConstraintFDerivGateaux, hObjectiveFDerivGateaux,
      hFirstCorrectionDisplacement, hCABnonneg, hInverseBound, hMmultPos, hMultiplierBound⟩
  let KConstraint : ℝ := max (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) 1
  let KObjective : ℝ := max (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) 1
  refine ⟨KConstraint, ?_, KObjective, ?_, ?_, ?_⟩
  · -- Keep one positive constraint-model constant dominating the exact quadratic coefficient.
    dsimp [KConstraint]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
  · -- Keep one positive objective-model constant dominating the exact quadratic coefficient.
    dsimp [KObjective]
    exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
  · intro k l hk hnext
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hConstraintQuadratic :=
      firstCorrectionConstraintQuadratic_of_closedBallControl
        method
        hFeasibleModel
        hC2c
        hTubeSegment
        hTubeSubsetBall
        hLConstraintNonneg
        hConstraintLipschitzRadius
        hConstraintFDerivGateaux
        hFirstCorrectionDisplacement
        (k := k)
        (l := l)
        hk
        hnext
    -- The first analytic field is exactly the closed-ball quadratic residual estimate.
    calc
      ‖method.constraint (method.trialPoint k l 1)‖ ≤
        (LConstraint * (Mdisp ^ (2 : ℕ) + 1)) * τ ^ (2 : ℕ) := by
          simpa [τ] using hConstraintQuadratic
      _ ≤ KConstraint * τ ^ (2 : ℕ) := by
          dsimp [KConstraint]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro k l hk hnext
    let τ : ℝ :=
      generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
        ‖method.reducedGradient k‖
    have hObjectiveQuadratic :=
      firstCorrectionObjectiveQuadratic_of_tailControlData
        method
        hFeasibleModel
        hC2f
        hC2c
        (CAB := CAB)
        hTubeSegment
        hTubeSubsetBall
        hLConstraintNonneg
        hLObjectiveNonneg
        hConstraintLipschitzRadius
        hObjectiveLipschitzRadius
        hConstraintFDerivGateaux
        hObjectiveFDerivGateaux
        hFirstCorrectionDisplacement
        hMmultPos
        hMultiplierBound
        k
        l
        hk
        hnext
    -- The second analytic field is the same explicit `j = 1` upper model with one positive
    -- dominating coefficient.
    calc
      method.objective (method.trialPoint k l 1) ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : ℕ) +
          (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) * τ ^ (2 : ℕ) := by
            simpa [τ] using hObjectiveQuadratic
      _ ≤
        method.objective (method.iterate k) -
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ^ (2 : ℕ) +
          KObjective * τ ^ (2 : ℕ) := by
            have hCoeffScaled :
                (LObjective * Mdisp ^ (2 : ℕ) + Mmult * LConstraint) * τ ^ (2 : ℕ) ≤
                  KObjective * τ ^ (2 : ℕ) := by
              dsimp [KObjective]
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            have hPrefix :=
              add_le_add_left
                hCoeffScaled
                (method.objective (method.iterate k) -
                  generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                    ‖method.reducedGradient k‖ ^ (2 : ℕ))
            simpa [add_assoc, add_left_comm, add_comm] using hPrefix


/-- Helper for Chapter11 Theorem 11.3.3: the stage-local Step 5 residual test is definitionally
the same predicate as the method-level residual test on `method.trialPoint k l j`. -/
private lemma residualAcceptsAt_iff_residualAccepts
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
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
        method.trialBasic
        method.trialNonbasic
        k
        l
        j := by
  -- Normalize the stage aliases so both predicates speak about the same trial point.
  simp [GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientResidualAccepts,
    generalizedReducedGradientResidualAcceptsAt, generalizedReducedGradientTrialPointAt,
    generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize]

/-- Helper for Chapter11 Theorem 11.3.3: the stage-local Step 7 objective test is definitionally
the same predicate as the method-level objective test on `method.trialPoint k l j`. -/
private lemma objectiveAcceptsAt_iff_objectiveAccepts
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l j : ℕ) :
    generalizedReducedGradientObjectiveAcceptsAt
        method.objective
        method.constraint
        (fun _ ↦ method.basicJacobian k)
        (fun _ ↦ method.reducedGradient k)
        (fun _ ↦ method.initialStepSize k)
        (method.iterate k)
        l
        j ↔
      generalizedReducedGradientObjectiveAccepts
        method.objective
        method.iterate
        method.trialBasic
        method.trialNonbasic
        k
        l
        j := by
  -- Normalize the stage aliases so both predicates speak about the same trial point.
  simp [GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientObjectiveAccepts,
    generalizedReducedGradientObjectiveAcceptsAt, generalizedReducedGradientTrialPointAt,
    generalizedReducedGradientTrialPoint,
    generalizedReducedGradientStageTrialBasic, generalizedReducedGradientStageTrialNonbasic,
    generalizedReducedGradientTrialNonbasicAt, generalizedReducedGradientTrialStepSize]

/-- Helper for Chapter11 Theorem 11.3.3: if `j` is the first residual-acceptable correction in
the Step 5 window `jStart, ..., jStart + remaining - 1`, then the auxiliary search returns
exactly `some j`. -/
private lemma firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    ∀ {jStart remaining j : ℕ},
      jStart ≤ j →
      j < jStart + remaining →
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        method.trialBasic
        method.trialNonbasic
        k
        l
        j →
      (∀ i, jStart ≤ i → i < j →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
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
  intro jStart remaining
  induction remaining generalizing jStart with
  | zero =>
      intro j hjLower hjUpper _hResidual _hEarlier
      have hjUpper' : j < jStart := by
        simpa using hjUpper
      exact (not_lt_of_ge hjLower hjUpper').elim
  | succ remaining ih =>
      intro j hjLower hjUpper hResidual hEarlier
      by_cases hCurrent :
          generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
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
              j := (residualAcceptsAt_iff_residualAccepts method k l j).2 hCurrent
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
                  method.trialBasic
                  method.trialNonbasic
                  k
                  l
                  i := by
          intro i hiLower hiLt
          exact hEarlier i (le_trans (Nat.le_succ _) hiLower) hiLt
        have hTail :=
          ih hjLower' hjUpper' hResidual hEarlier'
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
          simpa [residualAcceptsAt_iff_residualAccepts method k l jStart] using hCurrent
        simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hCurrentAt, hTail]

/-- Helper for Chapter11 Theorem 11.3.3: if every Step 5 correction count in the auxiliary
window `jStart, ..., jStart + remaining - 1` fails the residual test, then the auxiliary search
returns `none`. -/
private lemma firstResidualAcceptedCorrectionAux_eq_none_of_forall_not_residualAccepts
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ) :
    ∀ {jStart remaining : ℕ},
      (∀ j, jStart ≤ j → j < jStart + remaining →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            j) →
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
        none := by
  intro jStart remaining
  induction remaining generalizing jStart with
  | zero =>
      intro _hReject
      simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux]
  | succ remaining ih =>
      intro hReject
      by_cases hCurrent :
          generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            jStart
      · exact (hReject jStart le_rfl (by omega) hCurrent).elim
      · have hRejectTail :
          ∀ j, jStart + 1 ≤ j → j < (jStart + 1) + remaining →
            ¬ generalizedReducedGradientResidualAccepts
                method.constraint
                method.εBar
                method.trialBasic
                method.trialNonbasic
                k
                l
                j := by
          intro j hjLower hjUpper
          exact hReject j (le_trans (Nat.le_succ _) hjLower) (by omega)
        have hTail := ih hRejectTail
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
          simpa [residualAcceptsAt_iff_residualAccepts method k l jStart] using hCurrent
        simp [generalizedReducedGradientFirstResidualAcceptedCorrectionAux, hCurrentAt, hTail]

/-- Helper for Chapter11 Theorem 11.3.3: if every Step 5 correction count in `1, ..., M` fails
the residual test, then the public Step 5 search returns `none`. -/
private lemma firstResidualAcceptedCorrection_eq_none_of_forall_not_residualAccepts
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ}
    (hReject :
      ∀ j, 1 ≤ j → j ≤ method.maxCorrections →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            j) :
    method.firstResidualAcceptedCorrection k l = none := by
  have hAux :
      generalizedReducedGradientFirstResidualAcceptedCorrectionAux
          method.constraint
          method.εBar
          (fun _ ↦ method.basicJacobian k)
          (fun _ ↦ method.reducedGradient k)
          (fun _ ↦ method.initialStepSize k)
          (method.iterate k)
          l
          1
          method.maxCorrections =
        none :=
    firstResidualAcceptedCorrectionAux_eq_none_of_forall_not_residualAccepts method k l
      (fun j hjLower hjUpper ↦ hReject j hjLower (by omega))
  -- The public Step 5 search is exactly the auxiliary search started at `jStart = 1`.
  simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
    generalizedReducedGradientStageFirstResidualAcceptedCorrection,
    generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux

/-- Helper for Chapter11 Theorem 11.3.3: any residual-acceptable Step 5 correction in the public
window `1, ..., M` forces the public Step 5 search to return some correction count. -/
lemma firstResidualAcceptedCorrection_eq_some_of_exists_residualAccepts
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l j : ℕ}
    (hjLower : 1 ≤ j)
    (hjUpper : j ≤ method.maxCorrections)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        method.trialBasic
        method.trialNonbasic
        k
        l
        j) :
    ∃ j0, method.firstResidualAcceptedCorrection k l = some j0 := by
  classical
  let P : ℕ → Prop := fun j0 ↦
    1 ≤ j0 ∧
      j0 ≤ method.maxCorrections ∧
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        method.trialBasic
        method.trialNonbasic
        k
        l
        j0
  have hExists : ∃ j0, P j0 := ⟨j, hjLower, hjUpper, hResidual⟩
  let j0 := Nat.find hExists
  have hj0Spec : P j0 := Nat.find_spec hExists
  refine ⟨j0, ?_⟩
  -- Choose the minimal residual-acceptable correction so the exact auxiliary-search lemma applies.
  have hEarlier :
      ∀ i, 1 ≤ i → i < j0 →
        ¬ generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            i := by
    intro i hiLower hiLt hResidualI
    have hiMem : P i := ⟨hiLower, le_trans (Nat.le_of_lt hiLt) hj0Spec.2.1, hResidualI⟩
    exact (not_le_of_gt hiLt) (Nat.find_min' hExists hiMem)
  have hj0Upper' : j0 < 1 + method.maxCorrections := by
    omega
  have hAux :
      generalizedReducedGradientFirstResidualAcceptedCorrectionAux
          method.constraint
          method.εBar
          (fun _ ↦ method.basicJacobian k)
          (fun _ ↦ method.reducedGradient k)
          (fun _ ↦ method.initialStepSize k)
          (method.iterate k)
          l
          1
          method.maxCorrections =
        some j0 :=
    firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
      hj0Spec.1
      hj0Upper'
      hj0Spec.2.2
      hEarlier
  simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
    generalizedReducedGradientStageFirstResidualAcceptedCorrection,
    generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux

/-- Helper for Chapter11 Theorem 11.3.3: any earlier rejected backtracking depth has no accepted
Step 6/Step 7 correction. -/
lemma acceptedCorrectionAt_eq_none_of_earlierBacktrackingRejected
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k l : ℕ}
    (hRejected :
      GeneralizedReducedGradientEarlierBacktrackRejection
        method.objective
        method.iterate
        method.constraint
        method.εBar
        method.maxCorrections
        method.trialBasic
        method.trialNonbasic
        k
        l) :
    method.acceptedCorrectionAt k l = none := by
  rcases hRejected with hNone | ⟨j, hjLower, hjUpper, hResidual, hFirst, hObjective⟩
  · -- If no residual-acceptable correction exists, the accepted-correction search is empty.
    have hFirstNone :=
      firstResidualAcceptedCorrection_eq_none_of_forall_not_residualAccepts
        method hNone
    have hFirstNone' :
        generalizedReducedGradientFirstResidualAcceptedCorrection
            method.constraint
            method.εBar
            (fun _ ↦ method.basicJacobian k)
            (fun _ ↦ method.reducedGradient k)
            (fun _ ↦ method.initialStepSize k)
            method.maxCorrections
            (method.iterate k)
            l =
          none := by
      simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
        generalizedReducedGradientStageFirstResidualAcceptedCorrection,
        generalizedReducedGradientFirstResidualAcceptedCorrection] using hFirstNone
    rw [GeneralizedReducedGradientMethod.acceptedCorrectionAt,
      generalizedReducedGradientStageAcceptedCorrectionAt,
      generalizedReducedGradientAcceptedCorrectionAt, hFirstNone']
  · -- If the first residual-acceptable correction fails Step 7, Step 6/Step 7 still returns `none`.
    have hFirstSome :
        method.firstResidualAcceptedCorrection k l = some j := by
      have hjUpper' : j < 1 + method.maxCorrections := by
        omega
      have hAux :
          generalizedReducedGradientFirstResidualAcceptedCorrectionAux
              method.constraint
              method.εBar
              (fun _ ↦ method.basicJacobian k)
              (fun _ ↦ method.reducedGradient k)
              (fun _ ↦ method.initialStepSize k)
              (method.iterate k)
              l
              1
              method.maxCorrections =
            some j :=
        firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
          hjLower
          hjUpper'
          hResidual
          hFirst
      simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
        generalizedReducedGradientStageFirstResidualAcceptedCorrection,
        generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux
    have hFirstSome' :
        generalizedReducedGradientFirstResidualAcceptedCorrection
            method.constraint
            method.εBar
            (fun _ ↦ method.basicJacobian k)
            (fun _ ↦ method.reducedGradient k)
            (fun _ ↦ method.initialStepSize k)
            method.maxCorrections
            (method.iterate k)
            l =
          some j := by
      simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
        generalizedReducedGradientStageFirstResidualAcceptedCorrection,
        generalizedReducedGradientFirstResidualAcceptedCorrection] using hFirstSome
    rw [GeneralizedReducedGradientMethod.acceptedCorrectionAt,
      generalizedReducedGradientStageAcceptedCorrectionAt,
      generalizedReducedGradientAcceptedCorrectionAt, hFirstSome']
    simp [objectiveAcceptsAt_iff_objectiveAccepts method k l j, hObjective]

/-- Helper for Chapter11 Theorem 11.3.3: at the accepted backtracking depth, the recorded Step
6/Step 7 correction count is also the public first residual-acceptable correction count. -/
private lemma firstResidualAcceptedCorrection_eq_some_acceptedCorrection
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.firstResidualAcceptedCorrection k (method.acceptedBacktrack k) =
      some (method.acceptedCorrection k) := by
  have hAccepted := method.acceptedCorrection_spec hk hnext
  -- Unfold the accepted search so the first-residual branch can be read off directly.
  rw [GeneralizedReducedGradientMethod.acceptedCorrectionAt,
    generalizedReducedGradientStageAcceptedCorrectionAt] at hAccepted
  suffices
      hFirstAccepted :
        generalizedReducedGradientFirstResidualAcceptedCorrection
            method.constraint
            method.εBar
            (fun _ ↦ method.basicJacobian k)
            (fun _ ↦ method.reducedGradient k)
            (fun _ ↦ method.initialStepSize k)
            method.maxCorrections
            (method.iterate k)
            (method.acceptedBacktrack k) =
          some (method.acceptedCorrection k) by
    simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
      generalizedReducedGradientStageFirstResidualAcceptedCorrection] using hFirstAccepted
  classical
  cases
      hFirst :
        generalizedReducedGradientFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          (fun _ ↦ method.basicJacobian k)
          (fun _ ↦ method.reducedGradient k)
          (fun _ ↦ method.initialStepSize k)
          method.maxCorrections
          (method.iterate k)
          (method.acceptedBacktrack k)
    with
  | none =>
      -- If no first residual-acceptable correction existed, the accepted search could not
      -- return the recorded accepted correction.
      simp [generalizedReducedGradientAcceptedCorrectionAt, hFirst] at hAccepted
  | some j =>
      by_cases hObjective :
          generalizedReducedGradientObjectiveAcceptsAt
            method.objective
            method.constraint
            (fun _ ↦ method.basicJacobian k)
            (fun _ ↦ method.reducedGradient k)
            (fun _ ↦ method.initialStepSize k)
            (method.iterate k)
            (method.acceptedBacktrack k)
            j
      · -- In the accepting branch, the recorded correction is exactly the first residual witness.
        have hj :
            j = method.acceptedCorrection k := by
          have hSome : some j = some (method.acceptedCorrection k) := by
            simpa [generalizedReducedGradientAcceptedCorrectionAt, hFirst, hObjective] using
              hAccepted
          exact Option.some.inj hSome
        subst hj
        rfl
      · -- If the Step 7 objective test failed, the accepted search would still return `none`.
        simp [generalizedReducedGradientAcceptedCorrectionAt, hFirst, hObjective] at hAccepted

/-- Helper for Chapter11 Theorem 11.3.3: if the first public Step 5 correction `j = 1` already
satisfies both the residual test and the Step 7 objective-decrease test, then the public
Step 6/Step 7 search accepts `j = 1`. -/
lemma acceptedCorrectionAt_eq_some_one_of_step5_one_and_objectiveAccepts
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (k l : ℕ)
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        method.trialBasic
        method.trialNonbasic
        k
        l
        1)
    (hObjective :
      generalizedReducedGradientObjectiveAccepts
        method.objective
        method.iterate
        method.trialBasic
        method.trialNonbasic
        k
        l
        1) :
    method.acceptedCorrectionAt k l = some 1 := by
  have hUpper : 1 < 1 + method.maxCorrections := by
    simpa using method.maxCorrections_pos
  have hFirst :
      method.firstResidualAcceptedCorrection k l = some 1 := by
    have hAux :=
      firstResidualAcceptedCorrectionAux_eq_some_of_firstResidual method k l
        le_rfl
        hUpper
        hResidual
        (by
          -- There are no earlier positive correction counts before `1`.
          intro i hiLower hiLt
          omega)
    -- Rewrite the owner-level Step 5 search as its auxiliary search started at `jStart = 1`.
    simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
      generalizedReducedGradientStageFirstResidualAcceptedCorrection,
      generalizedReducedGradientFirstResidualAcceptedCorrection] using hAux
  have hFirst' :
      generalizedReducedGradientFirstResidualAcceptedCorrection
          method.constraint
          method.εBar
          (fun _ ↦ method.basicJacobian k)
          (fun _ ↦ method.reducedGradient k)
          (fun _ ↦ method.initialStepSize k)
          method.maxCorrections
          (method.iterate k)
          l =
        some 1 := by
    simpa [GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection,
      generalizedReducedGradientStageFirstResidualAcceptedCorrection,
      generalizedReducedGradientFirstResidualAcceptedCorrection] using hFirst
  -- Once Step 5 returns `1`, the Step 6/Step 7 search succeeds exactly when the same witness
  -- passes the owner-level objective-decrease predicate.
  simp [GeneralizedReducedGradientMethod.acceptedCorrectionAt,
    generalizedReducedGradientStageAcceptedCorrectionAt,
    generalizedReducedGradientAcceptedCorrectionAt, hFirst',
    objectiveAcceptsAt_iff_objectiveAccepts method k l 1, hObjective]

/-- Helper for Chapter11 Theorem 11.3.3: if the explicit `j = 1` first correction already
passes both acceptance tests at the recorded accepted backtracking depth, then the stored accepted
trial point is exactly that explicit first correction. -/
lemma acceptedTrialPoint_eq_trialPoint_one_of_firstCorrectionAccepted
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hResidual :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        method.trialBasic
        method.trialNonbasic
        k
        (method.acceptedBacktrack k)
        1)
    (hObjective :
      generalizedReducedGradientObjectiveAccepts
        method.objective
        method.iterate
        method.trialBasic
        method.trialNonbasic
        k
        (method.acceptedBacktrack k)
        1) :
    method.acceptedTrialPoint k =
      method.trialPoint k (method.acceptedBacktrack k) 1 := by
  have hAcceptedAt :
      method.acceptedCorrectionAt k (method.acceptedBacktrack k) = some 1 :=
    acceptedCorrectionAt_eq_some_one_of_step5_one_and_objectiveAccepts
      method
      k
      (method.acceptedBacktrack k)
      hResidual
      hObjective
  have hSpec := method.acceptedCorrection_spec hk hnext
  have hAcceptedCorrection :
      method.acceptedCorrection k = 1 := by
    have hSome :
        some (method.acceptedCorrection k) = some 1 := by
      calc
        some (method.acceptedCorrection k) =
            method.acceptedCorrectionAt k (method.acceptedBacktrack k) := by
              simpa using hSpec.symm
        _ = some 1 := hAcceptedAt
    exact Option.some.inj hSome
  -- Rewrite the public accepted point after identifying the accepted correction count with `1`.
  simp [GeneralizedReducedGradientMethod.acceptedTrialPoint, hAcceptedCorrection]

/-- Helper for Chapter11 Theorem 11.3.3: if the accepted step product is below the explicit
`j = 1` residual/objective thresholds and below the Taylor absorption scale `δ / (2 K)`, then
the recorded accepted point is exactly the explicit first correction and inherits the desired
half-decrease estimate. -/
private lemma acceptedTrialPointHalfDecrease_of_smallAcceptedStep
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {ηResidual ηObjective KObjective δ : ℝ}
    (hδpos : 0 < δ)
    (hηObjectivePos : 0 < ηObjective)
    (hKObjectivePos : 0 < KObjective)
    (hFirstCorrectionResidual :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          ηResidual →
        generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            1)
    (hFirstCorrectionObjective :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          ηObjective →
        generalizedReducedGradientObjectiveAccepts
            method.objective
            method.iterate
            method.trialBasic
            method.trialNonbasic
            k
            l
            1)
    (hFirstCorrectionUpper :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        method.objective (method.trialPoint k l 1) ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : ℕ) +
            KObjective *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖) ^ (2 : ℕ))
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hGradLower : δ ≤ ‖method.reducedGradient k‖)
    (hTauResidual :
      method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ≤ ηResidual)
    (hTauObjective :
      method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ≤ δ * ηObjective)
    (hTauSmall :
      method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ≤
        δ / (2 * KObjective)) :
    method.objective (method.acceptedTrialPoint k) ≤
      method.objective (method.iterate k) -
        (method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2 := by
  let g : ℝ := ‖method.reducedGradient k‖
  let s : ℝ := method.acceptedTrialStepSize k
  let τ : ℝ := s * g
  have hspos : 0 < s := by
    dsimp [s]
    exact method.acceptedTrialStepSize_pos hk hnext
  have hgpos : 0 < g := lt_of_lt_of_le hδpos hGradLower
  have hStepLe :
      method.acceptedTrialStepSize k ≤ ηObjective := by
    have hTauObjective' :
        method.acceptedTrialStepSize k * g ≤ ηObjective * g := by
      have hDeltaScaled : δ * ηObjective ≤ g * ηObjective := by
        exact mul_le_mul_of_nonneg_right hGradLower hηObjectivePos.le
      exact le_trans (by simpa [g] using hTauObjective) (by simpa [mul_comm] using hDeltaScaled)
    nlinarith
  have hResidualAccepted :
      generalizedReducedGradientResidualAccepts
        method.constraint
        method.εBar
        method.trialBasic
        method.trialNonbasic
        k
        (method.acceptedBacktrack k)
        1 :=
    hFirstCorrectionResidual k (method.acceptedBacktrack k) hk hnext
      (by simpa [GeneralizedReducedGradientMethod.acceptedTrialStepSize] using hTauResidual)
  have hObjectiveAccepted :
      generalizedReducedGradientObjectiveAccepts
        method.objective
        method.iterate
        method.trialBasic
        method.trialNonbasic
        k
        (method.acceptedBacktrack k)
        1 :=
    hFirstCorrectionObjective k (method.acceptedBacktrack k) hk hnext hStepLe
  have hAcceptedEq :
      method.acceptedTrialPoint k =
        method.trialPoint k (method.acceptedBacktrack k) 1 :=
    acceptedTrialPoint_eq_trialPoint_one_of_firstCorrectionAccepted
      method
      hk
      hnext
      hResidualAccepted
      hObjectiveAccepted
  have hUpperAccepted :
      method.objective (method.acceptedTrialPoint k) ≤
        method.objective (method.iterate k) -
          s * g ^ (2 : ℕ) +
          KObjective * τ ^ (2 : ℕ) := by
    -- Rewrite the stored accepted point to the explicit first correction before using the
    -- uniform Taylor upper model on `j = 1`.
    rw [hAcceptedEq]
    simpa [s, g, τ, GeneralizedReducedGradientMethod.acceptedTrialStepSize] using
      hFirstCorrectionUpper k (method.acceptedBacktrack k) hk hnext
  have hTauNonneg : 0 ≤ τ := by
    dsimp [τ, s, g]
    exact mul_nonneg hspos.le (norm_nonneg _)
  have hTauMul :
      (2 * KObjective) * τ ≤ δ := by
    have hTauMul' :
        τ * (2 * KObjective) ≤ δ := by
      exact
        (le_div_iff₀ (show 0 < 2 * KObjective by positivity)).1
          (by simpa [τ] using hTauSmall)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hTauMul'
  have hQuadraticAbsorb :
      KObjective * τ ^ (2 : ℕ) ≤ (s * g ^ (2 : ℕ)) / 2 := by
    have hFirst :
        KObjective * τ ^ (2 : ℕ) ≤ τ * δ / 2 := by
      have hScaled :
          2 * (KObjective * τ ^ (2 : ℕ)) ≤ τ * δ := by
        calc
          2 * (KObjective * τ ^ (2 : ℕ)) = ((2 * KObjective) * τ) * τ := by
            ring
          _ ≤ δ * τ := by
            exact mul_le_mul_of_nonneg_right hTauMul hTauNonneg
          _ = τ * δ := by ring
      nlinarith
    have hSecond :
        τ * δ / 2 ≤ (s * g ^ (2 : ℕ)) / 2 := by
      dsimp [τ, s, g]
      nlinarith [hGradLower, hspos.le]
    exact le_trans hFirst hSecond
  -- Absorb the quadratic remainder into half of the first-order decrease on the small-`τ` branch.
  linarith

/-- Helper for Chapter11 Theorem 11.3.3: once one uniform residual threshold in
`αₖ,ₗ * ‖g̃ₖ‖` and one uniform objective threshold in `αₖ,ₗ` make the explicit first Step 5
correction pass both tests, the recorded accepted steplength product dominates the minimum of
the initial product and those two threshold scales. -/
lemma reducedGradientNorm_pos_of_continue
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    0 < ‖method.reducedGradient k‖ := by
  have hContinue := (method.active_succ_iff_not_terminatedAt hk).1 hnext
  have hNotTerminated :
      ¬ ‖method.reducedGradient k‖ ≤ method.ε := by
    simpa [GeneralizedReducedGradientMethod.terminatedAt] using hContinue.2
  -- The Step 3 stopping test would hold automatically at norm `0`, so every continuing stage
  -- must have strictly positive reduced-gradient norm.
  by_contra hNotPos
  have hNormLeZero : ‖method.reducedGradient k‖ ≤ 0 := le_of_not_gt hNotPos
  have hNormEqZero : ‖method.reducedGradient k‖ = 0 :=
    le_antisymm hNormLeZero (norm_nonneg _)
  have hTerminated : ‖method.reducedGradient k‖ ≤ method.ε := by
    rw [hNormEqZero]
    exact method.epsilon_nonneg
  exact hNotTerminated hTerminated

/-- Helper for Chapter11 Theorem 11.3.3: a quadratic bound on the explicit first-correction
constraint residual yields a uniform Step 5 acceptance threshold in the product
`αₖ,ₗ * ‖g̃ₖ‖`. -/
private lemma residualAccepts_of_firstCorrectionConstraintQuadraticBound
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {K : ℝ}
    (hK : K ∈ Set.Ioi (0 : ℝ))
    (hBound :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.constraint (method.trialPoint k l 1)‖ ≤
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
            method.trialBasic
            method.trialNonbasic
            k
            l
            1 := by
  let η : ℝ := min 1 (method.εBar / K)
  refine ⟨η, by
    -- Pick a positive radius dominated by both `1` and the residual tolerance ratio `ε̄ / K`.
    dsimp [η]
    exact lt_min zero_lt_one (div_pos method.epsilonBar_pos hK), ?_⟩
  intro k l hk hnext hSmall
  let τ : ℝ :=
    generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
      ‖method.reducedGradient k‖
  have hτnonneg : 0 ≤ τ := by
    -- The trial-step product is nonnegative at every continuing stage.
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
  -- Read the quadratic norm estimate as the public Step 5 residual-acceptance predicate.
  simpa [GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientResidualAccepts,
    generalizedReducedGradientTrialPoint, generalizedReducedGradientStageTrialPoint, τ]
    using le_trans hConstraintBound hKτsq_le_eps

/-- Helper for Chapter11 Theorem 11.3.3: a first-order-plus-quadratic upper model at the
explicit first correction yields a uniform Step 7 objective-acceptance threshold in the
absolute trial steplength `αₖ,ₗ`. -/
private lemma firstCorrectionObjectiveAccepts_of_upperModel_and_stepSize_le
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {K : ℝ}
    (hK : K ∈ Set.Ioi (0 : ℝ))
    (hUpper :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        method.objective (method.trialPoint k l 1) ≤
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
        generalizedReducedGradientObjectiveAccepts
            method.objective
            method.iterate
            method.trialBasic
            method.trialNonbasic
            k
            l
            1 := by
  let η : ℝ := (1 / 2) / K
  refine ⟨η, by
    -- Make the quadratic remainder strictly smaller than half of the linear decrease term.
    dsimp [η]
    exact div_pos (show (0 : ℝ) < 1 / 2 by norm_num) hK, ?_⟩
  intro k l hk hnext hAlphaSmall
  let α : ℝ := generalizedReducedGradientTrialStepSize (method.initialStepSize k) l
  let g : ℝ := ‖method.reducedGradient k‖
  have hAlphaPos : 0 < α := by
    -- Every continuing-stage trial steplength stays positive before the Step 6 search.
    dsimp [α]
    exact div_pos (method.initialStepSize_pos k hk hnext) (pow_pos (by norm_num) _)
  have hGradPos : 0 < g := method.reducedGradientNorm_pos_of_continue hk hnext
  have hCoeff : K * α ≤ 1 / 2 := by
    have hKmul : K * α ≤ K * η := by
      exact mul_le_mul_of_nonneg_left hAlphaSmall hK.le
    calc
      K * α ≤ K * η := hKmul
      _ = 1 / 2 := by
        calc
          K * η = K * ((1 / 2) / K) := by rfl
          _ = (K / K) * (1 / 2) := by ring
          _ = 1 * (1 / 2) := by rw [div_self (ne_of_gt hK)]
          _ = 1 / 2 := by ring
  have hRemainderLe :
      K * (α * g)^2 ≤ (α * g ^ (2 : Nat)) / 2 := by
    calc
      K * (α * g)^2 = (K * α) * (α * g ^ (2 : Nat)) := by ring
      _ ≤ (1 / 2) * (α * g ^ (2 : Nat)) := by
        gcongr
      _ = (α * g ^ (2 : Nat)) / 2 := by ring
  have hUpper' := hUpper k l hk hnext
  have hDecreaseHalf :
      method.objective (method.trialPoint k l 1) ≤
        method.objective (method.iterate k) - (α * g ^ (2 : Nat)) / 2 := by
    -- Absorb the quadratic term into half of the linear decrease.
    calc
      method.objective (method.trialPoint k l 1) ≤
        method.objective (method.iterate k) - α * g ^ (2 : Nat) + K * (α * g)^2 := hUpper'
      _ ≤ method.objective (method.iterate k) - α * g ^ (2 : Nat) +
          (α * g ^ (2 : Nat)) / 2 := by
            linarith [hRemainderLe]
      _ = method.objective (method.iterate k) - (α * g ^ (2 : Nat)) / 2 := by ring
  have hStrict :
      method.objective (method.trialPoint k l 1) <
        method.objective (method.iterate k) := by
    have hPositiveDrop : 0 < (α * g ^ (2 : Nat)) / 2 := by
      have hgSqPos : 0 < g ^ (2 : Nat) := by
        exact pow_pos hGradPos _
      positivity
    linarith
  simpa [GeneralizedReducedGradientMethod.trialPoint, GeneralizedReducedGradientMethod.trialBasic,
    GeneralizedReducedGradientMethod.trialNonbasic, generalizedReducedGradientObjectiveAccepts,
    generalizedReducedGradientTrialPoint, generalizedReducedGradientStageTrialPoint]
    using hStrict

/-- Helper for Chapter11 Theorem 11.3.3: on a tail where `δ ≤ ‖g̃ₖ‖`, a small product bound
`αₖ,ₗ * ‖g̃ₖ‖ ≤ η` forces the absolute Step 6 trial-steplength bound `αₖ,ₗ ≤ η / δ`. -/
private lemma trialStepSize_le_div_of_stepMulNorm_le_of_reducedGradientNorm_ge
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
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
  have hAlphaScaled : α * δ ≤ α * g := by
    -- Multiply the large-gradient lower bound by the nonnegative trial steplength.
    exact mul_le_mul_of_nonneg_left hGradLower hAlphaNonneg
  have hAlphaDeltaLe : α * δ ≤ η := by
    -- Compare `α * δ` to the assumed small product `α * ‖g̃ₖ‖`.
    exact le_trans hAlphaScaled (by simpa [α, g] using hStepMul)
  -- Divide by the positive lower bound `δ` to recover the absolute trial-steplength estimate.
  exact (le_div_iff₀ hδpos).2 (by simpa [α, mul_comm, mul_left_comm, mul_assoc] using hAlphaDeltaLe)

/-- Helper for Chapter11 Theorem 11.3.3: once one uniform residual threshold in
`αₖ,ₗ * ‖g̃ₖ‖` and one uniform objective threshold in `αₖ,ₗ` make the explicit first Step 5
correction pass both tests, the recorded accepted steplength product dominates the minimum of
the initial product and those two threshold scales. -/
private lemma acceptedStepNormLower_of_firstCorrectionAcceptance
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {ηResidual ηObjective : ℝ}
    (hFirstCorrectionResidual :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          ηResidual →
        generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            1)
    (hFirstCorrectionObjective :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          ηObjective →
        generalizedReducedGradientObjectiveAccepts
            method.objective
            method.iterate
            method.trialBasic
            method.trialNonbasic
            k
            l
            1) :
    ∀ k, 1 ≤ k → method.active (k + 1) →
      min
          (method.initialStepSize k * ‖method.reducedGradient k‖)
          (min
            ((ηObjective / 2) * ‖method.reducedGradient k‖)
            (ηResidual / 2)) ≤
        method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ := by
  intro k hk hnext
  let g : ℝ := ‖method.reducedGradient k‖
  by_cases hBacktrackZero : method.acceptedBacktrack k = 0
  · -- If the recorded backtracking depth is zero, the accepted steplength is the initial one.
    calc
      min
            (method.initialStepSize k * g)
            (min ((ηObjective / 2) * g) (ηResidual / 2))
          ≤ method.initialStepSize k * g := min_le_left _ _
      _ = method.acceptedTrialStepSize k * g := by
        simp [GeneralizedReducedGradientMethod.acceptedTrialStepSize,
          generalizedReducedGradientTrialStepSize, hBacktrackZero, g]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hBacktrackZero
    have hRejected :
        method.acceptedCorrectionAt k m = none := by
      -- Any earlier backtracking depth is rejected by the recorded Step 6 history.
      have hmLt : m < method.acceptedBacktrack k := by
        rw [hm]
        exact Nat.lt_succ_self m
      exact
        acceptedCorrectionAt_eq_none_of_earlierBacktrackingRejected
          method
          (method.earlierBacktrackingRejected k hk hnext m hmLt)
    have hThresholdLe :
        min ((ηObjective / 2) * g) (ηResidual / 2) ≤
          method.acceptedTrialStepSize k * g := by
      have hGradPos : 0 < g := method.reducedGradientNorm_pos_of_continue hk hnext
      by_contra hNotLe
      have hAcceptedLt :
          method.acceptedTrialStepSize k * g <
            min ((ηObjective / 2) * g) (ηResidual / 2) :=
        lt_of_not_ge hNotLe
      have hAcceptedLtObjective :
          method.acceptedTrialStepSize k * g < (ηObjective / 2) * g :=
        lt_of_lt_of_le hAcceptedLt (min_le_left _ _)
      have hAcceptedLtResidual :
          method.acceptedTrialStepSize k * g < ηResidual / 2 :=
        lt_of_lt_of_le hAcceptedLt (min_le_right _ _)
      have hPrevResidual :
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) m *
              g <
            ηResidual := by
        have hRewriteProd :
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) m * g =
              2 * (method.acceptedTrialStepSize k * g) := by
          -- One fewer halving doubles the accepted Step 6 steplength.
          simp [GeneralizedReducedGradientMethod.acceptedTrialStepSize,
            generalizedReducedGradientTrialStepSize, hm, g]
          ring
        rw [hRewriteProd]
        nlinarith
      have hAcceptedStepLt :
          method.acceptedTrialStepSize k < ηObjective / 2 := by
        nlinarith
      have hPrevObjective :
          generalizedReducedGradientTrialStepSize (method.initialStepSize k) m <
            ηObjective := by
        have hRewriteStep :
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) m =
              2 * method.acceptedTrialStepSize k := by
          simp [GeneralizedReducedGradientMethod.acceptedTrialStepSize,
            generalizedReducedGradientTrialStepSize, hm]
          ring
        rw [hRewriteStep]
        nlinarith
      have hResidual :=
        hFirstCorrectionResidual k m hk hnext hPrevResidual.le
      have hObjective :=
        hFirstCorrectionObjective k m hk hnext hPrevObjective.le
      have hAcceptedAtPrev :
          method.acceptedCorrectionAt k m = some 1 :=
        acceptedCorrectionAt_eq_some_one_of_step5_one_and_objectiveAccepts
          method
          k
          m
          hResidual
          hObjective
      rw [hRejected] at hAcceptedAtPrev
      simp at hAcceptedAtPrev
    calc
      min
            (method.initialStepSize k * g)
            (min ((ηObjective / 2) * g) (ηResidual / 2))
          ≤ min ((ηObjective / 2) * g) (ηResidual / 2) := min_le_right _ _
      _ ≤ method.acceptedTrialStepSize k * g := hThresholdLe


/-- Helper for Chapter11 Theorem 11.3.3: once the accepted steplength product has the mixed
lower bound and the accepted point satisfies a quantitative decrease estimate, the recorded
objective drop has the final mixed normal form needed by the summability argument. -/
private lemma acceptedObjectiveDrop_ge_mixedMin_of_stepLower_and_sufficientDecrease
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {β ηResidual ηObjective : ℝ}
    (hβpos : 0 < β)
    (hηResidualPos : 0 < ηResidual)
    (hηObjectivePos : 0 < ηObjective)
    (hStepLower :
      ∀ k, 1 ≤ k → method.active (k + 1) →
        min
            (method.initialStepSize k * ‖method.reducedGradient k‖)
            (min
              ((ηObjective / 2) * ‖method.reducedGradient k‖)
              (ηResidual / 2)) ≤
          method.acceptedTrialStepSize k * ‖method.reducedGradient k‖)
    (hSufficientDecrease :
      ∀ k, 1 ≤ k → method.active (k + 1) →
        method.objective (method.acceptedTrialPoint k) ≤
          method.objective (method.iterate k) -
            (method.acceptedTrialStepSize k * β * ‖method.reducedGradient k‖ ^ (2 : ℕ)) / 2) :
    ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) →
        C *
            min
              (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
              (min
                (‖method.reducedGradient k‖ ^ (2 : ℕ))
                (‖method.reducedGradient k‖)) ≤
          method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  let t : ℝ := min (1 : ℝ) (min (ηObjective / 2) (ηResidual / 2))
  have hObjectiveHalfNonneg : 0 ≤ ηObjective / 2 := by
    nlinarith [hηObjectivePos]
  have hResidualHalfNonneg : 0 ≤ ηResidual / 2 := by
    nlinarith [hηResidualPos]
  refine ⟨β * t / 2, ?_, ?_⟩
  · have htpos : 0 < t := by
      dsimp [t]
      exact lt_min zero_lt_one <| lt_min (by nlinarith [hηObjectivePos]) (by nlinarith [hηResidualPos])
    exact div_pos (mul_pos hβpos htpos) (by norm_num)
  · intro k hk hnext
    have hSuff := hSufficientDecrease k hk hnext
    have hStepPos : 0 < method.initialStepSize k := method.initialStepSize_pos k hk hnext
    have hNormNonneg : 0 ≤ ‖method.reducedGradient k‖ := norm_nonneg _
    let g : ℝ := ‖method.reducedGradient k‖
    let α : ℝ := method.initialStepSize k
    let s : ℝ := method.acceptedTrialStepSize k
    let cObjective : ℝ := ηObjective / 2
    let cResidual : ℝ := ηResidual / 2
    have hProdLower : min (α * g) (min (cObjective * g) cResidual) ≤ s * g := by
      simpa [g, α, s, cObjective, cResidual] using hStepLower k hk hnext
    have hProdScaled :
        (β / 2) * (g * min (α * g) (min (cObjective * g) cResidual)) ≤
          (s * β * g ^ (2 : ℕ)) / 2 := by
      have hMul :
          g * min (α * g) (min (cObjective * g) cResidual) ≤ g * (s * g) := by
        exact mul_le_mul_of_nonneg_left hProdLower hNormNonneg
      have hβhalfNonneg : 0 ≤ β / 2 := by
        nlinarith [hβpos]
      have hScaled :
          (β / 2) * (g * min (α * g) (min (cObjective * g) cResidual)) ≤
            (β / 2) * (g * (s * g)) :=
        mul_le_mul_of_nonneg_left hMul hβhalfNonneg
      calc
        (β / 2) * (g * min (α * g) (min (cObjective * g) cResidual))
            ≤ (β / 2) * (g * (s * g)) := hScaled
        _ = (s * β * g ^ (2 : ℕ)) / 2 := by
          dsimp [g]
          ring
    have hDrop :
        (s * β * g ^ (2 : ℕ)) / 2 ≤
          method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
      have hIterateEq :
          method.iterate (k + 1) = method.acceptedTrialPoint k :=
        method.nextState_eq_acceptedTrialPoint_of_not_terminatedAtState hk hnext
      rw [← hIterateEq] at hSuff
      nlinarith
    have hMinNonneg :
        0 ≤ min (α * g ^ (2 : ℕ)) g := by
      exact le_min (mul_nonneg hStepPos.le (pow_nonneg hNormNonneg _)) hNormNonneg
    have htNonneg : 0 ≤ t := by
      dsimp [t]
      exact le_min (show (0 : ℝ) ≤ 1 by norm_num) (le_min hObjectiveHalfNonneg hResidualHalfNonneg)
    have hMixedLe :
        t * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) ≤
          min (α * g ^ (2 : ℕ))
            (min (cObjective * g ^ (2 : ℕ)) (cResidual * g)) := by
      have htLeOne : t ≤ 1 := by
        dsimp [t]
        exact min_le_left _ _
      have htLeObjective : t ≤ cObjective := by
        dsimp [t]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      have htLeResidual : t ≤ cResidual := by
        dsimp [t]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      have hOuterLeSq :
          min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) ≤ g ^ (2 : ℕ) := by
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      have hOuterLeNorm :
          min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) ≤ g := by
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      apply le_min
      · calc
          t * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g)
              ≤ 1 * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) := by
                gcongr
          _ = min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) := by ring
          _ ≤ α * g ^ (2 : ℕ) := min_le_left _ _
      · apply le_min
        · calc
            t * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g)
                ≤ cObjective * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) := by
                  gcongr
            _ ≤ cObjective * g ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_left hOuterLeSq hObjectiveHalfNonneg
        · calc
            t * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g)
                ≤ cResidual * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g) := by
                gcongr
            _ ≤ cResidual * g := by
              exact mul_le_mul_of_nonneg_left hOuterLeNorm hResidualHalfNonneg
    have hRewriteMin :
        min (α * g ^ (2 : ℕ))
            (min (cObjective * g ^ (2 : ℕ)) (cResidual * g)) =
          g * min (α * g) (min (cObjective * g) cResidual) := by
      have hInner :
          g * min (cObjective * g) cResidual =
            min (cObjective * g ^ (2 : ℕ)) (cResidual * g) := by
        rw [mul_min_of_nonneg (cObjective * g) cResidual hNormNonneg]
        dsimp [g]
        ring
      have hOuter :
          g * min (α * g) (min (cObjective * g) cResidual) =
            min (α * g ^ (2 : ℕ)) (g * min (cObjective * g) cResidual) := by
        rw [mul_min_of_nonneg (α * g) (min (cObjective * g) cResidual) hNormNonneg]
        dsimp [g]
        ring
      calc
        min (α * g ^ (2 : ℕ)) (min (cObjective * g ^ (2 : ℕ)) (cResidual * g)) =
          min (α * g ^ (2 : ℕ)) (g * min (cObjective * g) cResidual) := by rw [hInner]
        _ = g * min (α * g) (min (cObjective * g) cResidual) := by rw [hOuter]
    -- Push the mixed term into the accepted-step sufficient-decrease estimate in scalar form.
    calc
      (β * t / 2) *
          min
            (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
            (min
              (‖method.reducedGradient k‖ ^ (2 : ℕ))
              (‖method.reducedGradient k‖)) =
        (β / 2) * (t * min (α * g ^ (2 : ℕ)) (min (g ^ (2 : ℕ)) g)) := by
          dsimp [t, α, g]
          ring
      _ ≤
          (β / 2) *
            min (α * g ^ (2 : ℕ))
              (min (cObjective * g ^ (2 : ℕ)) (cResidual * g)) := by
        exact mul_le_mul_of_nonneg_left hMixedLe (by nlinarith [hβpos])
      _ = (β / 2) * (g * min (α * g) (min (cObjective * g) cResidual)) := by
        rw [hRewriteMin]
      _ ≤ (s * β * g ^ (2 : ℕ)) / 2 := hProdScaled
      _ ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := hDrop

/-- Helper for Chapter11 Theorem 11.3.3: the repaired theorem-local threshold package keeps only
the residual threshold, objective threshold, and explicit `j = 1` upper model actually needed by
the mixed-drop endgame. -/
lemma uniformFirstCorrectionPackage
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hFirstCorrectionAnalytic : method.hasUniformFirstCorrectionEstimates) :
    ∃ KObjective ∈ Set.Ioi (0 : ℝ),
      ∃ ηResidual ∈ Set.Ioi (0 : ℝ),
        ∃ ηObjective ∈ Set.Ioi (0 : ℝ),
          (∀ k l, 1 ≤ k → method.active (k + 1) →
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖ ≤
              ηResidual →
            generalizedReducedGradientResidualAccepts
                method.constraint
                method.εBar
                method.trialBasic
                method.trialNonbasic
                k
                l
                1) ∧
          (∀ k l, 1 ≤ k → method.active (k + 1) →
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
              ηObjective →
            generalizedReducedGradientObjectiveAccepts
                method.objective
                method.iterate
                method.trialBasic
                method.trialNonbasic
                k
                l
                1) ∧
          ∀ k l, 1 ≤ k → method.active (k + 1) →
            method.objective (method.trialPoint k l 1) ≤
              method.objective (method.iterate k) -
                generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                  ‖method.reducedGradient k‖ ^ (2 : ℕ) +
                KObjective *
                  (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                    ‖method.reducedGradient k‖) ^ (2 : ℕ) := by
  rcases hFirstCorrectionAnalytic with
    ⟨KConstraint, hKConstraint, KObjective, hKObjective, hConstraintBound, hObjectiveUpper⟩
  rcases
      residualAccepts_of_firstCorrectionConstraintQuadraticBound
        method
        hKConstraint
        hConstraintBound with
    ⟨ηResidual, hηResidualPos, hResidual⟩
  rcases
      firstCorrectionObjectiveAccepts_of_upperModel_and_stepSize_le
        method
        hKObjective
        hObjectiveUpper with
    ⟨ηObjective, hηObjectivePos, hObjective⟩
  exact
    ⟨KObjective, hKObjective, ηResidual, hηResidualPos, ηObjective, hηObjectivePos,
      hResidual, hObjective, hObjectiveUpper⟩

/-- Helper for Chapter11 Theorem 11.3.3: once the repaired threshold package is in place, the
only remaining fixed-`δ` small-step work is to combine the accepted-step product lower bound with
the explicit `j = 1` half-decrease estimate. -/
private lemma acceptedObjectiveDrop_ge_uniform_of_smallAcceptedStep_onDeltaTail
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {KObjective ηResidual ηObjective δ δ0 : ℝ}
    (hδ0pos : 0 < δ0)
    (hδpos : 0 < δ)
    (hKObjectivePos : 0 < KObjective)
    (hηResidualPos : 0 < ηResidual)
    (hηObjectivePos : 0 < ηObjective)
    (hFirstCorrectionResidual :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖ ≤
          ηResidual →
        generalizedReducedGradientResidualAccepts
            method.constraint
            method.εBar
            method.trialBasic
            method.trialNonbasic
            k
            l
            1)
    (hFirstCorrectionObjective :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        generalizedReducedGradientTrialStepSize (method.initialStepSize k) l ≤
          ηObjective →
        generalizedReducedGradientObjectiveAccepts
            method.objective
            method.iterate
            method.trialBasic
            method.trialNonbasic
            k
            l
            1)
    (hFirstCorrectionUpper :
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        method.objective (method.trialPoint k l 1) ≤
          method.objective (method.iterate k) -
            generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
              ‖method.reducedGradient k‖ ^ (2 : ℕ) +
            KObjective *
              (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
                ‖method.reducedGradient k‖) ^ (2 : ℕ))
    (hInitialLower :
      ∀ k, 1 ≤ k → method.active (k + 1) →
        δ0 * ‖method.reducedGradient k‖ ≤ method.initialStepSize k) :
    let τSmall : ℝ :=
      min (ηResidual / 2) (min ((ηObjective / 2) * δ) (δ / (2 * KObjective)))
    ∃ c ∈ Set.Ioi (0 : ℝ),
      ∀ k, 1 ≤ k → method.active (k + 1) → δ ≤ ‖method.reducedGradient k‖ →
        method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ≤ τSmall →
          c ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  let τSmall : ℝ :=
    min (ηResidual / 2) (min ((ηObjective / 2) * δ) (δ / (2 * KObjective)))
  have hStepLower :
      ∀ k, 1 ≤ k → method.active (k + 1) →
        min
            (method.initialStepSize k * ‖method.reducedGradient k‖)
            (min
              ((ηObjective / 2) * ‖method.reducedGradient k‖)
              (ηResidual / 2)) ≤
          method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ :=
    acceptedStepNormLower_of_firstCorrectionAcceptance
      method
      hFirstCorrectionResidual
      hFirstCorrectionObjective
  have hτSmallPos : 0 < τSmall := by
    -- Keep one positive cutoff dominated by the residual, objective, and Taylor thresholds.
    have hTwoKPos : 0 < 2 * KObjective := by
      nlinarith [hKObjectivePos]
    dsimp [τSmall]
    refine lt_min (by nlinarith [hηResidualPos]) ?_
    refine lt_min (mul_pos (by nlinarith [hηObjectivePos]) hδpos) ?_
    exact div_pos hδpos hTwoKPos
  let cτ : ℝ := min (δ0 * δ ^ (2 : ℕ)) τSmall
  let c : ℝ := cτ * δ / 2
  have hcpos : 0 < c := by
    -- The uniform drop constant is the fixed product lower bound times the gradient floor `δ`.
    dsimp [c, cτ]
    refine div_pos ?_ (by norm_num)
    exact mul_pos (lt_min (mul_pos hδ0pos (pow_pos hδpos _)) hτSmallPos) hδpos
  refine ⟨c, hcpos, ?_⟩
  intro k hk hnext hGradLower hAcceptedSmall
  let g : ℝ := ‖method.reducedGradient k‖
  let s : ℝ := method.acceptedTrialStepSize k
  let τ : ℝ := s * g
  have hAlphaTauLower :
      cτ ≤ τ := by
    have hAlphaLower :
        δ0 * δ ^ (2 : ℕ) ≤ method.initialStepSize k * g := by
      have hgNonneg : 0 ≤ g := norm_nonneg _
      have hAlphaGe : δ0 * g ≤ method.initialStepSize k := by
        simpa [g] using hInitialLower k hk hnext
      have hSqLower : δ ≤ g := by simpa [g] using hGradLower
      calc
        δ0 * δ ^ (2 : ℕ) = (δ0 * δ) * δ := by ring
        _ ≤ (δ0 * g) * δ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSqLower hδ0pos.le)
            hδpos.le
        _ ≤ (δ0 * g) * g := by
          exact mul_le_mul_of_nonneg_left hSqLower (mul_nonneg hδ0pos.le hgNonneg)
        _ ≤ method.initialStepSize k * g := by
          exact mul_le_mul_of_nonneg_right hAlphaGe hgNonneg
    have hThresholdLower :
        τSmall ≤ min ((ηObjective / 2) * g) (ηResidual / 2) := by
      have hTauResidualBound : τSmall ≤ ηResidual / 2 := by
        dsimp [τSmall]
        exact min_le_left _ _
      have hObjectiveScaled :
          (ηObjective / 2) * δ ≤ (ηObjective / 2) * g := by
        exact mul_le_mul_of_nonneg_left hGradLower (by nlinarith [hηObjectivePos])
      have hTauObjectiveBound : τSmall ≤ (ηObjective / 2) * δ := by
        dsimp [τSmall]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      exact le_min (le_trans hTauObjectiveBound hObjectiveScaled) hTauResidualBound
    have hLower :
        cτ ≤
          min
            (method.initialStepSize k * g)
            (min ((ηObjective / 2) * g) (ηResidual / 2)) := by
      exact min_le_min hAlphaLower hThresholdLower
    exact le_trans hLower (by simpa [g, s, τ] using hStepLower k hk hnext)
  have hHalfDecrease :
      method.objective (method.acceptedTrialPoint k) ≤
        method.objective (method.iterate k) -
          (s * g ^ (2 : ℕ)) / 2 := by
    have hTauResidualBound : τSmall ≤ ηResidual / 2 := by
      dsimp [τSmall]
      exact min_le_left _ _
    have hTauObjectiveBound : τSmall ≤ (ηObjective / 2) * δ := by
      dsimp [τSmall]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hTauTaylorBound : τSmall ≤ δ / (2 * KObjective) := by
      dsimp [τSmall]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hAcceptedSmall' : τ ≤ τSmall := by
      dsimp [τ, s, g]
      exact hAcceptedSmall
    -- The small-step cutoff keeps the recorded accepted point on the explicit `j = 1` branch,
    -- where the quadratic term is absorbed into half of the linear decrease.
    refine
      acceptedTrialPointHalfDecrease_of_smallAcceptedStep
        method
        hδpos
        hηObjectivePos
        hKObjectivePos
        hFirstCorrectionResidual
        hFirstCorrectionObjective
        hFirstCorrectionUpper
        hk
        hnext
        ?_
        ?_
        ?_
        ?_
    · simpa [g] using hGradLower
    · calc
        τ ≤ τSmall := hAcceptedSmall'
        _ ≤ ηResidual / 2 := hTauResidualBound
        _ ≤ ηResidual := by nlinarith [hηResidualPos]
    · calc
        τ ≤ τSmall := hAcceptedSmall'
        _ ≤ (ηObjective / 2) * δ := hTauObjectiveBound
        _ ≤ δ * ηObjective := by ring_nf; nlinarith [hηObjectivePos, hδpos]
    · calc
        τ ≤ τSmall := hAcceptedSmall'
        _ ≤ δ / (2 * KObjective) := hTauTaylorBound
  have hDropLower :
      (s * g ^ (2 : ℕ)) / 2 ≤
        method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
    have hHalfDecrease' :
        method.objective (method.iterate (k + 1)) ≤
          method.objective (method.iterate k) - (s * g ^ (2 : ℕ)) / 2 := by
      simpa [method.nextState_eq_acceptedTrialPoint_of_not_terminatedAtState hk hnext] using
        hHalfDecrease
    linarith
  have hcLeStep :
      c ≤ (s * g ^ (2 : ℕ)) / 2 := by
    have hgNonneg : 0 ≤ g := norm_nonneg _
    have hcτNonneg : 0 ≤ cτ := (le_of_lt (lt_min (mul_pos hδ0pos (pow_pos hδpos _)) hτSmallPos))
    have hδLeG : δ ≤ g := by simpa [g] using hGradLower
    have hScaled :
        cτ * δ ≤ τ * g := by
      have hτPart : cτ * δ ≤ τ * δ := by
        exact mul_le_mul_of_nonneg_right hAlphaTauLower hδpos.le
      have hgPart : τ * δ ≤ τ * g := by
        have hτNonneg : 0 ≤ τ := le_trans hcτNonneg hAlphaTauLower
        exact mul_le_mul_of_nonneg_left hδLeG hτNonneg
      exact le_trans hτPart hgPart
    calc
      c = (cτ * δ) / 2 := by
        rfl
      _ ≤ (τ * g) / 2 := by
        exact div_le_div_of_nonneg_right hScaled (by norm_num)
      _ = (s * g ^ (2 : ℕ)) / 2 := by
        dsimp [τ, s, g]
        ring
  -- Push the fixed lower bound on `τ` and the gradient floor `δ` through the half-decrease
  -- estimate to obtain a stage-uniform objective drop.
  exact le_trans hcLeStep hDropLower

/-- Helper for Chapter11 Theorem 11.3.3: if the shifted reduced-gradient norms fail to converge
to `0`, then some positive lower bound occurs frequently along the shifted tail. -/
private lemma frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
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

/-- Helper for Chapter11 Theorem 11.3.3: a nonnegative sequence whose terms stay above a fixed
positive constant frequently must have partial sums that are unbounded above. -/
private lemma partialSums_unbounded_of_nonneg_and_frequently_ge
    (drop : ℕ → ℝ)
    {c : ℝ}
    (hc : 0 < c)
    (hNonneg : ∀ i, 0 ≤ drop i)
    (hFreq : ∃ᶠ i : ℕ in atTop, c ≤ drop i) :
    ∀ B : ℝ, ∃ N : ℕ, B < Finset.sum (Finset.range (N + 1)) drop := by
  obtain ⟨φ, hφMono, hφLarge⟩ := Filter.extraction_of_frequently_atTop hFreq
  let partialSum : ℕ → ℝ := fun N ↦ Finset.sum (Finset.range (N + 1)) drop
  have hLowerAlongSubsequence :
      ∀ n : ℕ, (n + 1 : ℝ) * c ≤ partialSum (φ n) := by
    intro n
    induction n with
    | zero =>
        -- The first selected index contributes at least one copy of `c` to the partial sum.
        have hSingle :
            drop (φ 0) ≤ partialSum (φ 0) := by
          dsimp [partialSum]
          exact Finset.single_le_sum (fun i _ ↦ hNonneg i) (by simp)
        have hBase : c ≤ partialSum (φ 0) := le_trans (hφLarge 0) hSingle
        simpa using hBase
    | succ n ih =>
        have hPrefixLe :
            partialSum (φ n) ≤ Finset.sum (Finset.range (φ (n + 1))) drop := by
          dsimp [partialSum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro i hi
            simp only [Finset.mem_range] at hi ⊢
            exact lt_of_lt_of_le hi (Nat.succ_le_of_lt (hφMono (Nat.lt_succ_self n)))
          · intro i _ _
            exact hNonneg i
        have hCurrent :
            c ≤ drop (φ (n + 1)) := hφLarge (n + 1)
        -- One more selected large term pushes the next partial sum up by at least `c`.
        have hStep :
            ((n : ℝ) + 1) * c + c ≤ partialSum (φ (n + 1)) := by
          calc
            ((n : ℝ) + 1) * c + c ≤ partialSum (φ n) + drop (φ (n + 1)) := by
              have hIh : ((n : ℝ) + 1) * c ≤ partialSum (φ n) := by
                simpa using ih
              exact add_le_add hIh hCurrent
            _ ≤ Finset.sum (Finset.range (φ (n + 1))) drop + drop (φ (n + 1)) := by
                  gcongr
            _ = partialSum (φ (n + 1)) := by
                  dsimp [partialSum]
                  rw [Finset.sum_range_succ]
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, left_distrib, right_distrib] using hStep
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt (B / c)
  refine ⟨φ n, ?_⟩
  have hBlt :
      B < (n : ℝ) * c := by
    exact (div_lt_iff₀ hc).mp hn
  have hnLe :
      (n : ℝ) * c ≤ (n + 1 : ℝ) * c := by
    nlinarith [hc]
  exact lt_of_lt_of_le hBlt <| le_trans hnLe (hLowerAlongSubsequence n)

/-- Helper for Chapter11 Theorem 11.3.3: on a tail where the ratio lower bound gives
`δ₀ * ‖g̃ₖ‖ ≤ α_k⁽⁰⁾` and `δ ≤ ‖g̃ₖ‖`, the mixed minimum in the final drop estimate already
dominates a fixed positive scalar depending only on `δ₀` and `δ`. -/
private lemma mixedMinLowerBound_onDeltaTail
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    {δ0 δ : ℝ}
    (hδ0pos : 0 < δ0)
    (hδpos : 0 < δ)
    (hInitialLower :
      ∀ k, 1 ≤ k → method.active (k + 1) →
        δ0 * ‖method.reducedGradient k‖ ≤ method.initialStepSize k)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1))
    (hGradLower : δ ≤ ‖method.reducedGradient k‖) :
    min
        (δ0 * δ ^ (3 : ℕ))
        (min (δ ^ (2 : ℕ)) δ) ≤
      min
        (method.initialStepSize k * ‖method.reducedGradient k‖ ^ (2 : ℕ))
        (min (‖method.reducedGradient k‖ ^ (2 : ℕ))
          (‖method.reducedGradient k‖)) := by
  let g : ℝ := ‖method.reducedGradient k‖
  have hgNonneg : 0 ≤ g := norm_nonneg _
  have hAlphaLower : δ0 * g ≤ method.initialStepSize k := by
    -- Read the ratio lower bound in the scalar notation used by the mixed-min normal form.
    simpa [g] using hInitialLower k hk hnext
  have hDeltaSqLower : δ ^ (2 : ℕ) ≤ g ^ (2 : ℕ) := by
    -- The fixed `δ` tail lower bound propagates through squaring.
    nlinarith [hGradLower, hδpos]
  have hDeltaCubeLower :
      δ0 * δ ^ (3 : ℕ) ≤ method.initialStepSize k * g ^ (2 : ℕ) := by
    -- Combine the ratio lower bound with `δ ≤ ‖g̃ₖ‖` to lower-bound the mixed cubic term.
    have hCube :
        δ ^ (3 : ℕ) ≤ g ^ (3 : ℕ) := by
      exact pow_le_pow_left₀ hδpos.le hGradLower 3
    calc
      δ0 * δ ^ (3 : ℕ) ≤ δ0 * g ^ (3 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hCube hδ0pos.le
      _ = (δ0 * g) * g ^ (2 : ℕ) := by ring
      _ ≤ method.initialStepSize k * g ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_right hAlphaLower (pow_nonneg hgNonneg _)
  have hDeltaNormLower : δ ≤ g := by
    simpa [g] using hGradLower
  -- Each branch of the fixed mixed minimum is bounded by the corresponding stage-dependent term.
  exact
    min_le_min
      hDeltaCubeLower
      (min_le_min hDeltaSqLower hDeltaNormLower)

/-- Helper for Chapter11 Theorem 11.3.3: the complementary fixed-`δ` large-step branch is the
only remaining tail-local obstruction after the small-step branch has been isolated. -/
private lemma acceptedObjectiveDrop_ge_uniform_of_largeAcceptedStep_onDeltaTail
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (_hC2f : ContDiff ℝ 2 method.objective)
    (_hC2c : ContDiff ℝ 2 method.constraint)
    (_hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (_hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasUniformFirstCorrectionTailControl)
    (_hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    ∀ {δ τSmall : ℝ},
      0 < δ →
      0 < τSmall →
      ∃ c ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → method.active (k + 2) →
          δ ≤ ‖method.reducedGradient k‖ →
          τSmall ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ →
            c ≤
              method.objective (method.iterate k) -
                method.objective (method.iterate (k + 1)) := by
  intro δ τSmall hδpos hτSmallPos
  rcases hTailControl with
    ⟨_tube, _hTubeCompact, _Mmult, _hMmultPos, _hTubeSegment, _hMultiplierBound,
      hLargeStepDrop⟩
  -- Read the large-step branch directly from the owner-level tail-control package.
  exact hLargeStepDrop hδpos hτSmallPos

/-- Helper for Chapter11 Theorem 11.3.3: on any tail where the reduced-gradient norms stay
uniformly above `δ > 0`, the accepted objective drops have a positive uniform lower bound that
depends only on `δ`, the Step 3 ratio lower bound, and the explicit uniform
first-correction tail-control bridge used by the current owner model. -/
private lemma acceptedObjectiveDrop_ge_uniform_of_reducedGradientNorm_ge_of_step3
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasUniformFirstCorrectionTailControl)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    ∀ {δ0 δ : ℝ},
      0 < δ0 →
      0 < δ →
      (∀ k, 1 ≤ k → method.active (k + 1) →
        δ0 * ‖method.reducedGradient k‖ ≤ method.initialStepSize k) →
      ∃ c ∈ Set.Ioi (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → δ ≤ ‖method.reducedGradient k‖ →
          c ≤ method.objective (method.iterate k) - method.objective (method.iterate (k + 1)) := by
  intro δ0 δ hδ0pos hδpos hInitialLower
  have hFirstCorrectionAnalytic :
      method.hasUniformFirstCorrectionEstimates :=
    hasUniformFirstCorrectionEstimates_of_tailControl
      method
      hC2f
      hC2c
      hFeasibleModel
      hBoundedInverse
      (by
        obtain ⟨tube, ht, M, hm, hs, hmul, _⟩ := hTailControl
        exact ⟨tube, ht, M, hm, hs, hmul⟩)
  rcases
      uniformFirstCorrectionPackage
        method
        hFirstCorrectionAnalytic with
    ⟨KObjective, hKObjectivePos, ηResidual, hηResidualPos, ηObjective, hηObjectivePos,
      hFirstCorrectionResidual, hFirstCorrectionObjective, hFirstCorrectionUpper⟩
  have hKObjectivePos' : 0 < KObjective := hKObjectivePos
  have hηResidualPos' : 0 < ηResidual := hηResidualPos
  have hηObjectivePos' : 0 < ηObjective := hηObjectivePos
  let τSmall : ℝ :=
    min (ηResidual / 2) (min ((ηObjective / 2) * δ) (δ / (2 * KObjective)))
  have hStepLower :
      ∀ k, 1 ≤ k → method.active (k + 1) →
        min
            (method.initialStepSize k * ‖method.reducedGradient k‖)
            (min
              ((ηObjective / 2) * ‖method.reducedGradient k‖)
              (ηResidual / 2)) ≤
          method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ :=
    acceptedStepNormLower_of_firstCorrectionAcceptance
      method
      hFirstCorrectionResidual
      hFirstCorrectionObjective
  have hτSmallPos : 0 < τSmall := by
    -- The branch cutoff is positive because each retained threshold is positive.
    have hTwoKPos : 0 < 2 * KObjective := by
      nlinarith [hKObjectivePos']
    dsimp [τSmall]
    refine lt_min (by nlinarith [hηResidualPos']) ?_
    refine lt_min (mul_pos (by nlinarith [hηObjectivePos']) hδpos) ?_
    exact div_pos hδpos hTwoKPos
  rcases
      acceptedObjectiveDrop_ge_uniform_of_smallAcceptedStep_onDeltaTail
        method
        hδ0pos
        hδpos
        hKObjectivePos'
        hηResidualPos'
        hηObjectivePos'
        hFirstCorrectionResidual
        hFirstCorrectionObjective
        hFirstCorrectionUpper
        hInitialLower with
    ⟨cSmall, hcSmallPos, hSmallDrop⟩
  rcases
      acceptedObjectiveDrop_ge_uniform_of_largeAcceptedStep_onDeltaTail
        method
        hC2f
        hC2c
        hFeasibleModel
        hBoundedInverse
        hTailControl
        hNonterminating
        hδpos
        hτSmallPos with
    ⟨cLarge, hcLargePos, hLargeDrop⟩
  have hcSmallPos' : 0 < cSmall := hcSmallPos
  have hcLargePos' : 0 < cLarge := hcLargePos
  refine ⟨min cSmall cLarge, by
    exact lt_min hcSmallPos' hcLargePos', ?_⟩
  intro k hk hnext hGradLower
  have hnext2 : method.active (k + 2) :=
    hNonterminating (k + 2) (Nat.succ_le_succ (Nat.zero_le (k + 1)))
  by_cases hSmall :
      method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ ≤ τSmall
  · -- The small-step branch closes through the explicit `j = 1` half-decrease estimate.
    exact le_trans (min_le_left _ _) (hSmallDrop k hk hnext hGradLower hSmall)
  · have hLarge : τSmall ≤ method.acceptedTrialStepSize k * ‖method.reducedGradient k‖ :=
        le_of_not_ge hSmall
    -- The complementary branch is the fixed-`δ` compactness argument isolated above.
    exact le_trans (min_le_right _ _) (hLargeDrop k hk hnext hnext2 hGradLower hLarge)

/-- Variant with a fixed positive lower bound on the normalized initial
steps and a separate large-step decrease assumption. This uses a different
step rule from the diminishing ratio of equation (11.3.6). -/
theorem tendsto_reducedGradientNorm_zero_or_objective_tendsto_atBot_of_ratio_lower_bound
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasUniformFirstCorrectionTailControl)
    (hLower :
      method.toRun.initialStepSizeLowerBoundByReducedGradient)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k) :
    Tendsto (fun k : ℕ ↦ ‖method.reducedGradient k‖) atTop (nhds (0 : ℝ)) ∨
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot := by
  by_cases hObjective : Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot
  · exact Or.inr hObjective
  · left
    -- Route correction: the non-`atBot` branch only needs a tail-local large-gradient
    -- contradiction, not a global first-correction package over every stage and backtracking
    -- depth.
    rcases
        hLower with
      ⟨δ0, hδ0pos, hInitialLower⟩
    have hShifted :
        Tendsto (fun i : ℕ ↦ ‖method.reducedGradient (i + 1)‖) atTop (nhds (0 : ℝ)) := by
      by_contra hNotShifted
      obtain ⟨δ, hδpos, hFreqGrad⟩ :=
        frequently_shiftedReducedGradientNorm_ge_of_not_tendsto_zero method hNotShifted
      rcases
          acceptedObjectiveDrop_ge_uniform_of_reducedGradientNorm_ge_of_step3
            method
            hC2f
            hC2c
            hFeasibleModel
            hBoundedInverse
            hTailControl
            hNonterminating
            hδ0pos
            hδpos
            hInitialLower with
        ⟨c, hcpos, hDrop⟩
      let drop : ℕ → ℝ := fun i ↦
        method.objective (method.iterate (i + 1)) -
          method.objective (method.iterate (i + 2))
      have hDropNonneg : ∀ i, 0 ≤ drop i := by
        intro i
        have hStrict :=
          method.objectiveStrictDecrease_succ hNonterminating i
        dsimp [drop]
        linarith
      have hFreqDrop : ∃ᶠ i : ℕ in atTop, c ≤ drop i := by
        refine hFreqGrad.mono ?_
        intro i hGrad
        have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
        have hnext : method.active (i + 2) :=
          hNonterminating (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
        simpa [drop] using hDrop (i + 1) hi1 hnext hGrad
      rcases
          method.objectiveDropPartialSums_bddAbove_of_notAtBot
            hNonterminating
            hObjective with
        ⟨B, hB⟩
      obtain ⟨N, hN⟩ :=
        partialSums_unbounded_of_nonneg_and_frequently_ge
          drop
          hcpos
          hDropNonneg
          hFreqDrop
          B
      exact (not_lt_of_ge (hB N)) hN
    -- Remove the one-step shift to recover the original reduced-gradient sequence.
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hShifted


/-- Compact first-correction segments imply a displacement bound and the
two quadratic estimates used in backtracking. -/
lemma firstCorrectionEstimates_of_boundedTube
    (method : @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleModel : method.feasibleSetEncodesConstraintZeroSet)
    (hBoundedInverse :
      method.toRun.uniformlyBoundedBasicJacobianInverse)
    (hTailControl : method.hasBoundedCorrectionTube) :
    method.hasUniformFirstCorrectionEstimates ∧ ∃ M : ℝ, 0 < M ∧
      ∀ k l, 1 ≤ k → method.active (k + 1) →
        ‖method.trialPoint k l 1 - method.iterate k‖ ≤
          M * (generalizedReducedGradientTrialStepSize (method.initialStepSize k) l *
            ‖method.reducedGradient k‖) := by
  refine ⟨hasUniformFirstCorrectionEstimates_of_tailControl method hC2f hC2c
    hFeasibleModel hBoundedInverse hTailControl, ?_⟩
  obtain ⟨_, _, _, _, M, _, _, _, _, _, _, _, _, _, _, hdisp, _⟩ :=
    firstCorrectionClosedBallControl_of_tailControl method hC2f hC2c hFeasibleModel
      hBoundedInverse hTailControl
  refine ⟨max M 1, one_pos.trans_le (le_max_right _ _), fun k l hk hn =>
    (hdisp k l hk hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
  exact mul_nonneg (div_nonneg (method.initialStepSize_pos k hk hn).le
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) (norm_nonneg _)

end GeneralizedReducedGradientMethod

end Chapter11Theorem1133
