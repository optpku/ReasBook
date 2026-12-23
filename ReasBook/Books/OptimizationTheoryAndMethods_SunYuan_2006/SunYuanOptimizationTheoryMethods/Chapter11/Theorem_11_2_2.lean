/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.BoundedTaylor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_8
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_2_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.ConstraintGram
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.EscapeRun
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.EscapeSteep
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.QuadraticUpperModel
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.Stationarity

noncomputable section

open Filter
open scoped BigOperators Matrix.Norms.Frobenius

section Chapter11Theorem1122

variable {basicDim nonbasicDim : ℕ}

local notation "BasicPoint" => EuclideanSpace ℝ (Fin basicDim)
local notation "NonbasicPoint" => EuclideanSpace ℝ (Fin nonbasicDim)
local notation "Point" => BasicPoint × NonbasicPoint

namespace VariableEliminationMethod

/-
Algorithm 11.2.1 itself now owns the split-space update, reduced-space objects, Step 2
specification, and the `VariableEliminationMethod` owner. This theorem file reuses those
declarations directly instead of maintaining a parallel local copy.
-/

local notation "Method" => @_root_.VariableEliminationMethod basicDim nonbasicDim

/-
Core reusable constraint-Gram, stationarity, and upper-model declarations for this item live in
the item-owned foundation modules under `SunYuanOptimizationTheoryMethods/Chapter11/
Theorem_11_2_2/`. This numbered file keeps the source-facing convergence theorem and the
theorem-local analytic helpers.
-/

/-- The elimination graph `x_N ↦ (φ x_N, x_N)` is twice continuously differentiable. In the
abstract `VariableEliminationMethod` owner, this source-faithful owner-side regularity package
also records the uniform reduced-objective quadratic upper model along active Step 4 rays that
the source proof uses implicitly through the equality constraints. -/
def hasTwiceContDiffEliminationGraph
    (method : Method) : Prop :=
  ContDiff ℝ 2 method.graphPoint ∧ method.hasUniformReducedObjectiveQuadraticUpperModel

/-- The owner-side regularity package for Theorem 11.2.2 includes the twice continuously
differentiable elimination graph map. -/
theorem contDiff_graphPoint_of_hasTwiceContDiffEliminationGraph
    {method : Method} (hGraphC2 : method.hasTwiceContDiffEliminationGraph) :
    ContDiff ℝ 2 method.graphPoint :=
  hGraphC2.1

/-- The owner-side regularity package for Theorem 11.2.2 includes the uniform reduced-objective
quadratic upper model needed for the exact-line-search descent estimate on active rays. -/
theorem upperModel_of_hasTwiceContDiffEliminationGraph
    {method : Method} (hGraphC2 : method.hasTwiceContDiffEliminationGraph) :
    method.hasUniformReducedObjectiveQuadraticUpperModel :=
  hGraphC2.2

/-- The normalized cosine factor for the angle between the Step 3 direction `d̄_k` and the
reduced gradient `g̃_k`. The source assumption `(11.2.24)` uses its square, so the sign
convention is immaterial. -/
def reducedDirectionCosine
    (method : Method) (k : ℕ) : ℝ :=
  -inner ℝ (method.direction k) (method.reducedGradient k) /
    (‖method.direction k‖ * ‖method.reducedGradient k‖)

/-- The source condition `(11.2.24)` is formalized by the divergence of the partial sums of
`(cos ⟨d̄_k, g̃_k⟩)^2` to `+∞`. The source indexing starts at `k = 1`, matching
`Finset.Icc 1 N`. -/
def reducedDirectionCosineSqPartialSumsDiverge
    (method : Method) : Prop :=
  Tendsto
    (fun N : ℕ ↦
      Finset.sum (Finset.Icc 1 N) fun k ↦ (method.reducedDirectionCosine k) ^ (2 : ℕ))
    atTop
    atTop

/-- Helper for Chapter11 Theorem 11.2.2: on the active tail `k + 1`, the norm of the split
stationarity residual is exactly the norm of the reduced gradient. -/
lemma stationarityResidualNorm_eq_reducedGradientNorm_succ
    (method : Method)
    (hActive : ∀ k, 1 ≤ k → method.active k) :
    ∀ k : ℕ, ‖method.stationarityResidualAt (k + 1)‖ = ‖method.reducedGradient (k + 1)‖ := by
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hactive : method.active (k + 1) := hActive (k + 1) hk
  -- Replace the split residual by the `(0, g̃_(k+1))` normal form coming from Step 2.
  rw [method.stationarityResidualAt_eq_zero_reducedGradient_of_active hk hactive]
  simp

/-- Helper for Chapter11 Theorem 11.2.2: on the active tail `k + 1`, the norm of the Algorithm
11.2.1 Step 2 stationarity residual also agrees with the norm of the reduced gradient. -/
lemma stepTwoStationarityResidualNorm_eq_reducedGradientNorm_succ
    (method : Method)
    (hActive : ∀ k, 1 ≤ k → method.active k) :
    ∀ k : ℕ, ‖method.stepTwoStationarityResidualAt (k + 1)‖ = ‖method.reducedGradient (k + 1)‖ := by
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hactive : method.active (k + 1) := hActive (k + 1) hk
  -- Rewrite the Step 2 residual through the recorded residual and then through the
  -- `(0, g̃_(k+1))` normal form on the active tail.
  rw [method.stepTwoStationarityResidualAt_eq_stationarityResidualAt_of_active hk hactive,
    method.stationarityResidualAt_eq_zero_reducedGradient_of_active hk hactive]
  simp

/-- Helper for Chapter11 Theorem 11.2.2: an eventual equality transfers a `liminf = 0`
conclusion from one real sequence to the other. -/
lemma liminf_eq_zero_of_eventuallyEq
    {u v : ℕ → ℝ}
    (hEq : ∀ᶠ n : ℕ in atTop, u n = v n)
    (hZero : liminf v atTop = 0) :
    liminf u atTop = 0 := by
  -- Replace the tail sequence by an eventually equal one before reading off the same `liminf`.
  rw [liminf_congr hEq]
  exact hZero

/-- Helper for Chapter11 Theorem 11.2.2: every continuing Step 4 exact line search strictly
decreases the objective along the active tail. -/
lemma objectiveStrictDecrease_succ
    (method : Method)
    (hActive : ∀ k, 1 ≤ k → method.active k) :
    ∀ k : ℕ, method.objective (method.iterate (k + 2)) <
      method.objective (method.iterate (k + 1)) := by
  intro k
  have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hactive : method.active (k + 2) := hActive (k + 2) (Nat.succ_le_succ (Nat.zero_le (k + 1)))
  have hbaseActive : method.active (k + 1) := hActive (k + 1) hk
  have hDirection := method.direction_spec_of_active_succ hk hactive
  obtain ⟨α, hαpos, hαfeasible, hαimproves⟩ :=
    IsFeasibleDescentDirection.exists_feasible_improving_step hDirection
  have hStep := method.stepSize_spec_of_active_succ hk hactive
  have hαmem :
      α ∈ method.lineSearchDomain (method.iterate (k + 1)).2 (method.direction (k + 1)) := by
    exact
      (method.mem_lineSearchDomain_iff
        (method.iterate (k + 1)).2
        (method.direction (k + 1))
        α).2
        ⟨hαpos, hαfeasible⟩
  have hExactLe :
      method.reducedObjective
          ((method.iterate (k + 1)).2 +
            method.stepSize (k + 1) • method.direction (k + 1)) ≤
        method.reducedObjective ((method.iterate (k + 1)).2 + α • method.direction (k + 1)) := by
    -- The exact line-search step minimizes the reduced objective over every positive feasible step.
    exact (isMinOn_iff.mp hStep.isMinOn) α hαmem
  -- Compare the chosen exact step with the explicit improving step.
  calc
    method.objective (method.iterate (k + 2))
        = method.reducedObjective
            ((method.iterate (k + 1)).2 +
              method.stepSize (k + 1) • method.direction (k + 1)) := by
            rw [method.iterate_succ_eq_update hk hactive, method.update_eq,
              ← method.reducedObjective_eq]
    _ ≤ method.reducedObjective ((method.iterate (k + 1)).2 + α • method.direction (k + 1)) :=
      hExactLe
    _ < method.reducedObjective ((method.iterate (k + 1)).2) :=
      hαimproves
    _ = method.objective (method.iterate (k + 1)) := by
      rw [method.reducedObjective_eq, ← method.iterate_eq_graphPoint_of_active hk hbaseActive]

/-- Helper for Chapter11 Theorem 11.2.2: if the objective values do not tend to `-∞`, then the
active tail `k ↦ method.objective (method.iterate (k + 1))` converges to a finite lower bound. -/
lemma objectiveTailConverges_of_notAtBot
    (method : Method)
    (hActive : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    ∃ l : ℝ,
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) atTop (nhds l) ∧
        ∀ k : ℕ, l ≤ method.objective (method.iterate (k + 1)) := by
  have hanti : Antitone (fun k : ℕ ↦ method.objective (method.iterate (k + 1))) := by
    -- Convert the one-step strict decrease into an antitone tail objective sequence.
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact (method.objectiveStrictDecrease_succ hActive k).le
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
      -- Once the antitone sequence drops below `m`, it stays below `m`.
      refine Filter.eventually_atTop.2 ⟨N, ?_⟩
      intro k hk
      exact lt_of_le_of_lt (hanti hk) hObj_lt_m
    have hEventuallyLower :
        ∀ᶠ k : ℕ in atTop, m < method.objective (method.iterate (k + 1)) := by
      -- The limit point forces the tail back into every right neighborhood of `l`.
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

/-- Helper for Chapter11 Theorem 11.2.2: the tail objective drops telescope exactly over
`Finset.range (N + 1)`. -/
lemma objectiveDropSum_range_eq
    (method : Method) :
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
      -- Append the next drop and cancel the middle objective value explicitly.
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

/-- Helper for Chapter11 Theorem 11.2.2: if the objective does not tend to `-∞`, then the
partial sums of the shifted objective drops stay uniformly bounded above. -/
lemma objectiveDropPartialSums_bddAbove_of_notAtBot
    (method : Method)
    (hActive : ∀ k, 1 ≤ k → method.active k)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    ∃ B : ℝ,
      ∀ N : ℕ,
        Finset.sum (Finset.range (N + 1))
          (fun i ↦ method.objective (method.iterate (i + 1)) -
            method.objective (method.iterate (i + 2))) ≤ B := by
  rcases method.objectiveTailConverges_of_notAtBot hActive hObjective with ⟨l, _, hlower⟩
  refine ⟨method.objective (method.iterate 1) - l, ?_⟩
  intro N
  -- Telescope the shifted drop sum and then use the lower bound on the tail objective.
  rw [method.objectiveDropSum_range_eq N]
  linarith [hlower (N + 1)]

/-- Helper for Chapter11 Theorem 11.2.2: the source divergence condition `(11.2.24)` is
equivalent to divergence of the shifted partial sums indexed by `i + 1`. -/
lemma tailReducedDirectionCosineSqPartialSumsDiverge
    (method : Method)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge) :
    Tendsto
      (fun N : ℕ ↦
        Finset.sum (Finset.range (N + 1))
          (fun i ↦ (method.reducedDirectionCosine (i + 1)) ^ (2 : ℕ)))
      atTop
      atTop := by
  have hShift :
      Tendsto
        (fun N : ℕ ↦
          Finset.sum (Finset.Icc 1 (N + 1))
            (fun k ↦ (method.reducedDirectionCosine k) ^ (2 : ℕ)))
        atTop
        atTop := by
    -- Shift the original divergence statement so the partial sums start at `k = 1`.
    have hShiftBase :
        Tendsto
          ((fun N : ℕ ↦
            Finset.sum (Finset.Icc 1 N)
              (fun k ↦ (method.reducedDirectionCosine k) ^ (2 : ℕ))) ∘
            fun a : ℕ ↦ a + 1)
          atTop
          atTop := by
      simpa [VariableEliminationMethod.reducedDirectionCosineSqPartialSumsDiverge] using
        hCosine.comp (Filter.tendsto_add_atTop_nat 1)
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
  -- Rewrite the `Finset.range` sum as a mapped `Finset.Icc` sum over the shifted index `i + 1`.
  change
    Finset.sum (Finset.Icc 1 (N + 1))
      (fun k ↦ (method.reducedDirectionCosine k) ^ (2 : ℕ)) =
    Finset.sum (Finset.range (N + 1))
      (fun i ↦ (method.reducedDirectionCosine (i + 1)) ^ (2 : ℕ))
  rw [← hMap]
  simp [succEmbedding]

/-- Helper for Chapter11 Theorem 11.2.2: a uniform exact-line-search decrease estimate on the
shifted reduced-gradient tail reduces the remaining argument to finite-sum bookkeeping. -/
lemma reducedDirectionCosine_sq_mul_reducedGradientNorm_sq_eq_descentRatio_sq
    (method : Method) {i : ℕ} (hactive : method.active (i + 2)) :
    ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) *
        (method.reducedDirectionCosine (i + 1)) ^ (2 : ℕ) =
      ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
        ‖method.direction (i + 1)‖) ^ (2 : ℕ) := by
  have hk : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
  have hDescent :
      inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) < 0 :=
    method.direction_descent_of_active_succ hk hactive
  have hDirectionNe : method.direction (i + 1) ≠ 0 := by
    -- The strict descent inequality rules out the zero direction.
    intro hZero
    simp [hZero] at hDescent
  have hGradientNe : method.reducedGradient (i + 1) ≠ 0 := by
    -- The same strict descent inequality rules out the zero reduced gradient.
    intro hZero
    simp [hZero] at hDescent
  have hDirectionNormNe : ‖method.direction (i + 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hDirectionNe
  have hGradientNormNe : ‖method.reducedGradient (i + 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hGradientNe
  -- Normalize the cosine definition once, then cancel the shared reduced-gradient norm.
  rw [VariableEliminationMethod.reducedDirectionCosine]
  field_simp [hDirectionNormNe, hGradientNormNe]

/-- Helper for Chapter11 Theorem 11.2.2: on each active stage, the recorded objective drop is
exactly the reduced-objective drop produced by the Step 4 update. -/
lemma objectiveDrop_eq_reducedObjectiveDrop_of_activeStage
    (method : Method) {i : ℕ} (hk : 1 ≤ i + 1) (hactive : method.active (i + 2)) :
    method.objective (method.iterate (i + 1)) -
        method.objective (method.iterate (i + 2)) =
      method.reducedObjective ((method.iterate (i + 1)).2) -
        method.reducedObjective
          ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1)) := by
  have hBaseActive : method.active (i + 1) := by
    exact (method.active_succ_iff_not_terminatedAt hk).1 hactive |>.1
  -- Rewrite both iterates through the active-stage graph-point and Step 4 update APIs.
  calc
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
        = method.reducedObjective ((method.iterate (i + 1)).2) -
            method.objective (method.iterate (i + 2)) := by
              rw [method.reducedObjective_eq,
                ← method.iterate_eq_graphPoint_of_active hk hBaseActive]
    _ = method.reducedObjective ((method.iterate (i + 1)).2) -
          method.reducedObjective
            ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1)) := by
          rw [method.iterate_succ_eq_update hk hactive, method.update_eq,
            ← method.reducedObjective_eq
              ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1))]

/-- Helper for Chapter11 Theorem 11.2.2: the exact Step 4 line search can be compared against any
other positive reduced-feasible trial step on the same active stage. -/
lemma reducedObjectiveDrop_ge_of_mem_lineSearchDomain
    (method : Method) {i : ℕ} (hk : 1 ≤ i + 1) (hactive : method.active (i + 2))
    {β : ℝ}
    (hβmem :
      β ∈ method.lineSearchDomain ((method.iterate (i + 1)).2) (method.direction (i + 1))) :
    method.reducedObjective ((method.iterate (i + 1)).2) -
        method.reducedObjective
          ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1)) ≥
      method.reducedObjective ((method.iterate (i + 1)).2) -
        method.reducedObjective ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) := by
  have hStep := method.stepSize_spec_of_active_succ hk hactive
  have hExactLe :
      method.reducedObjective
          ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1)) ≤
        method.reducedObjective ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) := by
    -- The accepted Step 4 steplength minimizes the reduced objective over the feasible ray.
    exact (isMinOn_iff.mp hStep.isMinOn) β hβmem
  -- Subtract the exact-step inequality from the common base objective value.
  linarith

/-- Helper for Chapter11 Theorem 11.2.2: any positive trial step whose endpoint stays strictly
inside the complement-distance ball is admissible for the reduced Step 4 line-search domain. -/
lemma mem_lineSearchDomain_of_mul_norm_lt_infDist
    (method : Method) {xN dBar : NonbasicPoint} {β : ℝ}
    (hβpos : 0 < β)
    (hβlt : β * ‖dBar‖ < Metric.infDist xN (method.reducedFeasibleSet)ᶜ) :
    β ∈ method.lineSearchDomain xN dBar := by
  rw [method.mem_lineSearchDomain_iff]
  refine ⟨hβpos, ?_⟩
  have hdist :
      dist (xN + β • dBar) xN <
        Metric.infDist xN (method.reducedFeasibleSet)ᶜ := by
    -- Rewrite the trial-point distance to the base point as `β * ‖dBar‖`.
    simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hβpos] using hβlt
  have hmemBall :
      xN + β • dBar ∈ Metric.ball xN (Metric.infDist xN (method.reducedFeasibleSet)ᶜ) :=
    hdist
  -- The open ball of radius `infDist xN (Xᶜ)` stays inside the reduced feasible set.
  exact Metric.ball_infDist_compl_subset hmemBall

/-- Helper for Chapter11 Theorem 11.2.2: every active Step 4 stage admits a positive comparison
trial step that stays in the reduced line-search domain and is bounded above by the target
descent-ratio step length. -/
lemma descentRatioTrial_memLineSearchDomain_of_activeStage
    (method : Method) {M : ℝ} (hM : 0 < M)
    {i : ℕ} (hk : 1 ≤ i + 1) (hactive : method.active (i + 2)) :
    ∃ β : ℝ,
      0 < β ∧
        β ≤ ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
          (M * ‖method.direction (i + 1)‖ ^ (2 : ℕ))) ∧
        β ∈ method.lineSearchDomain ((method.iterate (i + 1)).2) (method.direction (i + 1)) := by
  have hDirection := method.direction_spec_of_active_succ hk hactive
  rcases hDirection.1.small_segment_mem with ⟨δ, hδpos, hδmem⟩
  have hDescent :
      inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) < 0 :=
    method.direction_descent_of_active_succ hk hactive
  have hDirectionNe : method.direction (i + 1) ≠ 0 := by
    -- The strict descent inequality rules out the zero Step 3 direction.
    intro hZero
    simp [hZero] at hDescent
  have hDirectionNormPos : 0 < ‖method.direction (i + 1)‖ :=
    norm_pos_iff.mpr hDirectionNe
  have hTrialRatioPos :
      0 <
        ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
          (M * ‖method.direction (i + 1)‖ ^ (2 : ℕ))) := by
    -- The model-based comparison step is positive because the directional derivative is
    -- strictly negative and the denominator is positive.
    have hNumeratorPos :
        0 < -inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) := by
      linarith
    have hDenominatorPos :
        0 < M * ‖method.direction (i + 1)‖ ^ (2 : ℕ) := by
      exact mul_pos hM (sq_pos_of_pos hDirectionNormPos)
    exact div_pos hNumeratorPos hDenominatorPos
  let β : ℝ :=
    min
      (((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
        (M * ‖method.direction (i + 1)‖ ^ (2 : ℕ))))
      (δ / 2)
  have hHalfDeltaPos : 0 < δ / 2 := by
    exact div_pos hδpos (by norm_num)
  have hβpos : 0 < β := by
    -- Choose the smaller of the model step and the local feasible-direction radius.
    dsimp [β]
    exact lt_min hTrialRatioPos hHalfDeltaPos
  have hβleRatio :
      β ≤ ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
        (M * ‖method.direction (i + 1)‖ ^ (2 : ℕ))) := by
    dsimp [β]
    exact min_le_left _ _
  have hβleDelta : β ≤ δ := by
    -- The half-radius choice keeps the trial point inside the feasible-direction segment.
    have hβleHalfDelta : β ≤ δ / 2 := by
      dsimp [β]
      exact min_le_right _ _
    linarith
  have hβmemIcc : β ∈ Set.Icc (0 : ℝ) δ := by
    exact ⟨le_of_lt hβpos, hβleDelta⟩
  have hβfeasible :
      (method.iterate (i + 1)).2 + β • method.direction (i + 1) ∈ method.reducedFeasibleSet := by
    -- Use the local feasible-direction segment guaranteed by the Step 3 descent-direction data.
    exact hδmem β hβmemIcc
  refine ⟨β, hβpos, hβleRatio, ?_⟩
  -- Package the chosen comparison step into the exact Step 4 line-search domain.
  exact (method.mem_lineSearchDomain_iff
    ((method.iterate (i + 1)).2)
    (method.direction (i + 1))
    β).2 ⟨hβpos, hβfeasible⟩

/-- Helper for Chapter11 Theorem 11.2.2: the source equality-feasible hypothesis makes every
elimination-graph point feasible. -/
lemma graphPoint_mem_feasibleSet_of_hFeasibleSet
    (method : Method)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet) :
    ∀ xN : NonbasicPoint, method.graphPoint xN ∈ method.feasibleSet := by
  intro xN
  -- Transfer graph-point feasibility directly from the source equation `constraint = 0`.
  exact hFeasibleSet (method.graphPoint xN) (by
    simpa [VariableEliminationMethod.graphPoint_eq] using method.constraint_graph_eq_zero xN)

/-- Helper for Chapter11 Theorem 11.2.2: if every elimination-graph point is feasible, then the
reduced Step 4 line-search domain is just the positive ray. -/
lemma lineSearchDomain_eq_Ioi_of_graphPoint_mem_feasibleSet
    (method : Method)
    (hGraphFeasible : ∀ xN : NonbasicPoint, method.graphPoint xN ∈ method.feasibleSet)
    (xN dBar : NonbasicPoint) :
    method.lineSearchDomain xN dBar = Set.Ioi (0 : ℝ) := by
  ext α
  rw [Set.mem_Ioi, method.mem_lineSearchDomain_iff]
  constructor
  · intro hα
    exact hα.1
  · intro hα
    -- Replace reduced feasibility by the source graph-point feasibility hypothesis.
    refine ⟨hα, ?_⟩
    rw [method.mem_reducedFeasibleSet_iff]
    exact hGraphFeasible (xN + α • dBar)

/-- Helper for Chapter11 Theorem 11.2.2: once every graph point is feasible, the accepted Step 4
steplength is an exact line-search step on the whole nonnegative ray of the reduced objective. -/
lemma stepSize_isExactLineSearchOnNonnegativeRay_of_activeStage
    (method : Method)
    (hGraphFeasible : ∀ xN : NonbasicPoint, method.graphPoint xN ∈ method.feasibleSet)
    {i : ℕ} (hk : 1 ≤ i + 1) (hactive : method.active (i + 2)) :
    IsExactLineSearchStepOnNonnegativeRay
      method.reducedObjective
      ((method.iterate (i + 1)).2)
      (method.direction (i + 1))
      (method.stepSize (i + 1)) := by
  let xN := (method.iterate (i + 1)).2
  let dBar := method.direction (i + 1)
  let α := method.stepSize (i + 1)
  have hStep := method.stepSize_spec_of_active_succ hk hactive
  refine (isExactLineSearchStepOnNonnegativeRay_iff _ _ _ _).2 ?_
  refine ⟨le_of_lt (FeasiblePointExactLineSearch.pos hStep), ?_⟩
  intro β hβ
  rcases lt_or_eq_of_le hβ with hβpos | rfl
  · have hβmem : β ∈ method.lineSearchDomain xN dBar := by
      -- Under graph-point feasibility, every positive step belongs to the Step 4 domain.
      rw [method.lineSearchDomain_eq_Ioi_of_graphPoint_mem_feasibleSet hGraphFeasible,
        Set.mem_Ioi]
      exact hβpos
    -- Compare the exact Step 4 steplength with an arbitrary positive ray step.
    simpa [xN, dBar, α, LineSearch.profile_apply] using
      (isMinOn_iff.mp hStep.isMinOn) β hβmem
  · have hDirection := method.direction_spec_of_active_succ hk hactive
    obtain ⟨β, hβpos, hβfeasible, hβimproves⟩ :=
      IsFeasibleDescentDirection.exists_feasible_improving_step hDirection
    have hβmem : β ∈ method.lineSearchDomain xN dBar := by
      exact (method.mem_lineSearchDomain_iff xN dBar β).2 ⟨hβpos, hβfeasible⟩
    have hExactLe :
        method.reducedObjective (xN + α • dBar) ≤
          method.reducedObjective (xN + β • dBar) := by
      -- The accepted Step 4 steplength is minimal among all positive feasible steps.
      exact (isMinOn_iff.mp hStep.isMinOn) β hβmem
    have hStrict :
        method.reducedObjective (xN + α • dBar) <
          method.reducedObjective (xN + 0 • dBar) := by
      -- Compare the accepted step with an explicit improving feasible trial step.
      calc
        method.reducedObjective (xN + α • dBar)
            ≤ method.reducedObjective (xN + β • dBar) := hExactLe
        _ < method.reducedObjective xN := hβimproves
        _ = method.reducedObjective (xN + 0 • dBar) := by simp
    -- The exact step therefore also beats the zero step, which closes the `Set.Ici` endpoint.
    simpa [xN, dBar, α, LineSearch.profile_apply, LineSearch.profile_zero] using hStrict.le

/-- Helper for Chapter11 Theorem 11.2.2: the accepted Step 4 steplength minimizes the reduced
objective on every subset of the reduced line-search domain that still contains the accepted
step. -/
lemma stepSize_isMinOn_subset_of_lineSearchDomain_of_activeStage
    (method : Method)
    {i : ℕ} (hk : 1 ≤ i + 1) (hactive : method.active (i + 2))
    {S : Set ℝ}
    (hSubset :
      S ⊆ method.lineSearchDomain ((method.iterate (i + 1)).2) (method.direction (i + 1)))
    (hStepMem : method.stepSize (i + 1) ∈ S) :
    IsMinOn
      (fun β : ℝ ↦
        method.reducedObjective
          ((method.iterate (i + 1)).2 + β • method.direction (i + 1)))
      S
      (method.stepSize (i + 1)) := by
  have hStep := method.stepSize_spec_of_active_succ hk hactive
  let _ := hStepMem
  -- Restrict the exact Step 4 optimality statement from the full reduced line-search domain to
  -- the smaller comparison set `S`.
  refine isMinOn_iff.mpr ?_
  intro β hβ
  exact (isMinOn_iff.mp hStep.isMinOn) β (hSubset hβ)

/-- Helper for Chapter11 Theorem 11.2.2: once the chosen descent-ratio trial step satisfies the
quadratic upper model, its drop already has the target descent-ratio normal form. -/
lemma descentRatioTrial_drop_ge_of_upperModel
    {obj0 objβ deriv dirNorm M : ℝ}
    (hM : 0 < M)
    (hDirNorm : 0 < dirNorm)
    (hUpper :
      objβ ≤ obj0 + ((-deriv) / (M * dirNorm ^ (2 : ℕ))) * deriv +
        (M / 2) * (((-deriv) / (M * dirNorm ^ (2 : ℕ))) ^ (2 : ℕ)) * dirNorm ^ (2 : ℕ)) :
    (1 / (2 * M)) * (((-deriv) / dirNorm) ^ (2 : ℕ)) ≤ obj0 - objβ := by
  have hMne : M ≠ 0 := ne_of_gt hM
  have hDirNormNe : dirNorm ≠ 0 := ne_of_gt hDirNorm
  have hRewrite :
      obj0 + ((-deriv) / (M * dirNorm ^ (2 : ℕ))) * deriv +
          (M / 2) * (((-deriv) / (M * dirNorm ^ (2 : ℕ))) ^ (2 : ℕ)) * dirNorm ^ (2 : ℕ) =
        obj0 - (1 / (2 * M)) * (((-deriv) / dirNorm) ^ (2 : ℕ)) := by
    -- Normalize the trial-step formula to the final square-over-norm expression.
    field_simp [hMne, hDirNormNe]
    ring
  have hBound :
      objβ ≤ obj0 - (1 / (2 * M)) * (((-deriv) / dirNorm) ^ (2 : ℕ)) := by
    -- Replace the model upper bound by its simplified scalar normal form.
    simpa [hRewrite] using hUpper
  -- Move the simplified upper bound to the drop side.
  linarith

/-- Only the comparison step minimizing the quadratic model on a descent
ray is needed. In particular there is no bound required along the entire ray. -/
def hasComparisonStepUpperBound (method : Method) : Prop :=
  ∃ M ∈ Set.Ioi (0 : ℝ), ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
    ∀ β, 0 ≤ β →
      β = (- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
        (M * ‖method.direction (i + 1)‖ ^ 2) →
      method.reducedObjective
          ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) ≤
        method.reducedObjective ((method.iterate (i + 1)).2) +
          β * inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) +
          (M / 2) * ‖β • method.direction (i + 1)‖ ^ 2

theorem hasComparisonStepUpperBound_of_uniform (method : Method)
    (h : method.hasUniformReducedObjectiveQuadraticUpperModel) :
    method.hasComparisonStepUpperBound := by
  obtain ⟨M, hM, hm⟩ := h
  exact ⟨M, hM, fun i hi ha β hβ _ => hm i hi ha β hβ⟩

/-- Bounded reduced iterates suffice for a uniform estimate at the comparison
steps. No bound on the Hessian outside a bounded neighborhood is used. -/
theorem hasComparisonStepUpperBound_of_bounded (method : Method)
    (hf : ContDiff ℝ 2 method.reducedObjective)
    (hb : Bornology.IsBounded (Set.range fun k => (method.iterate k).2)) :
    method.hasComparisonStepUpperBound := by
  obtain ⟨M, hM, h⟩ := hf.exists_uniform_quadratic_remainder_of_isBounded hb
  refine ⟨M, hM, fun i hi ha β hβ he => ?_⟩
  let x := (method.iterate (i + 1)).2
  let d := method.direction (i + 1)
  let g := method.reducedGradient (i + 1)
  have hg : g = gradient method.reducedObjective x :=
    method.reducedGradient_eq_of_active hi ((method.active_succ_iff_not_terminatedAt hi).mp ha).1
  have hd : 0 < ‖d‖ := by
    have hneg : inner ℝ d g < 0 := method.direction_descent_of_active_succ hi ha
    exact norm_pos_iff.mpr (fun he => by simp [he] at hneg)
  obtain ⟨hD, ht⟩ := h x ⟨i + 1, rfl⟩
  have hgM : ‖g‖ ≤ M := by
    rw [hg]
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map] at hD
    exact hD
  have hstep : ‖β • d‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
    change β = -inner ℝ d g / (M * ‖d‖ ^ 2) at he
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hneg : -inner ℝ d g ≤ ‖d‖ * M :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hgM hd.le))
    nlinarith only [mul_le_mul_of_nonneg_right hneg hd.le]
  have hr := ht _ hstep
  rw [Real.norm_eq_abs] at hr
  have hlin : fderiv ℝ method.reducedObjective x (β • d) = β * inner ℝ d g := by
    rw [map_smul, smul_eq_mul, ← inner_gradient_left, ← hg, real_inner_comm]
  rw [hlin] at hr
  change method.reducedObjective (x + β • d) ≤
    method.reducedObjective x + β * inner ℝ d g + M / 2 * ‖β • d‖ ^ 2
  linarith only [(abs_le.mp hr).2]

/-- Exact line search attains at least the decrease at the model comparison step. -/
lemma reducedObjectiveDrop_ge_descentRatioSq_of_upperModel
    (method : Method)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hUpperModel : method.hasComparisonStepUpperBound) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
        A * ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
              ‖method.direction (i + 1)‖) ^ (2 : ℕ) ≤
          method.reducedObjective ((method.iterate (i + 1)).2) -
            method.reducedObjective
              ((method.iterate (i + 1)).2 +
                method.stepSize (i + 1) • method.direction (i + 1)) := by
  have hGraphFeasible :
      ∀ xN : NonbasicPoint, method.graphPoint xN ∈ method.feasibleSet :=
    method.graphPoint_mem_feasibleSet_of_hFeasibleSet hFeasibleSet
  rcases hUpperModel with ⟨M, hMpos, hUpperModel⟩
  refine ⟨1 / (2 * M), by
    -- The final drop constant is positive because the upper-model constant is positive.
    have hTwoPos : 0 < (2 : ℝ) := by norm_num
    have hTwoMPos : 0 < 2 * M := mul_pos hTwoPos hMpos
    simpa [one_div] using one_div_pos.mpr hTwoMPos, ?_⟩
  intro i hk hactive
  have hExact :=
    method.stepSize_isExactLineSearchOnNonnegativeRay_of_activeStage hGraphFeasible hk hactive
  have hDescent :
      inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) < 0 :=
    method.direction_descent_of_active_succ hk hactive
  have hDirectionNe : method.direction (i + 1) ≠ 0 := by
    -- The strict descent inequality rules out the zero Step 3 direction.
    intro hZero
    simp [hZero] at hDescent
  have hDirectionNormPos : 0 < ‖method.direction (i + 1)‖ :=
    norm_pos_iff.mpr hDirectionNe
  let β : ℝ :=
    (- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
      (M * ‖method.direction (i + 1)‖ ^ (2 : ℕ))
  have hβnonneg : 0 ≤ β := by
    -- The comparison step on the full ray is nonnegative because the directional derivative is
    -- strictly negative and the denominator is positive.
    have hNumeratorPos :
        0 < -inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) := by
      linarith
    have hDenominatorPos :
        0 < M * ‖method.direction (i + 1)‖ ^ (2 : ℕ) := by
      exact mul_pos hMpos (sq_pos_of_pos hDirectionNormPos)
    exact div_nonneg hNumeratorPos.le hDenominatorPos.le
  have hExactLe :
      method.reducedObjective
          ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1)) ≤
        method.reducedObjective ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) := by
    -- Exact line search on the nonnegative ray compares the accepted step against the model step.
    exact hExact.optimal hβnonneg
  have hUpperAtTrial :
      method.reducedObjective ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) ≤
        method.reducedObjective ((method.iterate (i + 1)).2) +
          β * inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) +
          (M / 2) * ‖β • method.direction (i + 1)‖ ^ (2 : ℕ) :=
    hUpperModel i hk hactive β hβnonneg rfl
  have hTrialNormSq :
      ‖β • method.direction (i + 1)‖ ^ (2 : ℕ) =
        β ^ (2 : ℕ) * ‖method.direction (i + 1)‖ ^ (2 : ℕ) := by
    -- Expand the scaled norm square into the scalar-square times the direction norm square.
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|β| * ‖method.direction (i + 1)‖) ^ (2 : ℕ) =
          |β| ^ (2 : ℕ) * ‖method.direction (i + 1)‖ ^ (2 : ℕ) := by ring
      _ = β ^ (2 : ℕ) * ‖method.direction (i + 1)‖ ^ (2 : ℕ) := by rw [sq_abs]
  have hUpperAtTrial' :
      method.reducedObjective ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) ≤
        method.reducedObjective ((method.iterate (i + 1)).2) +
          β * inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) +
          (M / 2) * β ^ (2 : ℕ) * ‖method.direction (i + 1)‖ ^ (2 : ℕ) := by
    -- Rewrite the quadratic term on the trial point to the scalar normal form used below.
    rw [hTrialNormSq] at hUpperAtTrial
    simpa [mul_assoc, mul_left_comm, mul_comm] using hUpperAtTrial
  have hTrialDrop :
      (1 / (2 * M)) *
          (((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
              ‖method.direction (i + 1)‖) ^ (2 : ℕ)) ≤
        method.reducedObjective ((method.iterate (i + 1)).2) -
          method.reducedObjective ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) := by
    -- Normalize the quadratic upper model at the trial step to the target descent-ratio square.
    simpa [β] using
      (descentRatioTrial_drop_ge_of_upperModel hMpos hDirectionNormPos hUpperAtTrial')
  -- Subtract the exact-line-search comparison from the common base objective value.
  linarith

/-- Helper for Chapter11 Theorem 11.2.2: once the Chapter 2 exact-line-search hypotheses are
available globally for the reduced objective, each active Step 4 stage satisfies the stable
descent-ratio drop bound directly. -/
lemma reducedObjectiveDrop_ge_descentRatioSq_of_exactLineSearchBound
    (method : Method)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    {M : ℝ}
    (hM : 0 < M)
    (hC2 : ContDiffOn ℝ 2 method.reducedObjective Set.univ)
    (hHessianBound :
      ∀ z : NonbasicPoint, ‖fderiv ℝ (gradient method.reducedObjective) z‖ ≤ M) :
    ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
      (1 / (2 * M)) *
          ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
              ‖method.direction (i + 1)‖) ^ (2 : ℕ) ≤
        method.reducedObjective ((method.iterate (i + 1)).2) -
          method.reducedObjective
            ((method.iterate (i + 1)).2 +
              method.stepSize (i + 1) • method.direction (i + 1)) := by
  intro i hk hactive
  let xN := (method.iterate (i + 1)).2
  let dBar := method.direction (i + 1)
  let α := method.stepSize (i + 1)
  have hGraphFeasible :
      ∀ xN : NonbasicPoint, method.graphPoint xN ∈ method.feasibleSet :=
    method.graphPoint_mem_feasibleSet_of_hFeasibleSet hFeasibleSet
  have hBaseActive : method.active (i + 1) :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hactive).1
  have hDescent : IsDescentDirectionAt method.reducedObjective xN dBar := by
    -- Rewrite the active-stage descent inequality to the Chapter 2 owner.
    rw [isDescentDirectionAt_iff]
    simpa [xN, dBar] using method.direction_gradient_descent_of_active_succ hk hactive
  have hExact :
      IsExactLineSearchStepOnNonnegativeRay method.reducedObjective xN dBar α :=
    method.stepSize_isExactLineSearchOnNonnegativeRay_of_activeStage hGraphFeasible hk hactive
  have hDrop :=
      exactLineSearch_decrease_ge_half_inv_hessianBound_mul_gradientNormSq_mul_cosSq
        method.reducedObjective xN dBar α M hM hDescent hExact isOpen_univ
        (by
          intro z hz
          simp)
        hC2
        (by
          intro z hz
          simpa using hHessianBound z)
  have hCosSq :
      ‖gradient method.reducedObjective xN‖ ^ (2 : ℕ) *
          (Real.cos
              (InnerProductGeometry.angle dBar (-(gradient method.reducedObjective xN)))) ^
            (2 : ℕ) =
        ((- inner ℝ dBar (gradient method.reducedObjective xN)) / ‖dBar‖) ^ (2 : ℕ) := by
    -- Collapse Chapter 2's angle term to the normalized directional derivative.
    have hCos :
        ‖gradient method.reducedObjective xN‖ *
            Real.cos
              (InnerProductGeometry.angle dBar (-(gradient method.reducedObjective xN))) =
          (- inner ℝ dBar (gradient method.reducedObjective xN)) / ‖dBar‖ := by
      simpa [neg_div, real_inner_comm] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          method.reducedObjective xN dBar
    have hCosPow := congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hCos
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hCosPow
  -- Rewrite the Chapter 2 decrease bound to the theorem's descent-ratio normal form.
  calc
    (1 / (2 * M)) *
        ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
            ‖method.direction (i + 1)‖) ^ (2 : ℕ) =
      (1 / (2 * M)) * ‖gradient method.reducedObjective xN‖ ^ (2 : ℕ) *
          (Real.cos
              (InnerProductGeometry.angle dBar (-(gradient method.reducedObjective xN)))) ^
            (2 : ℕ) := by
          -- Replace the recorded reduced gradient by the canonical gradient at the active stage.
          rw [method.reducedGradient_eq_of_active hk hBaseActive, ← hCosSq]
          ring
    _ ≤ method.reducedObjective xN -
          method.reducedObjective (xN + α • dBar) := by
          simpa [xN, dBar, α] using hDrop

/-- Helper for Chapter11 Theorem 11.2.2: the analytic frontier is the stagewise quadratic upper
model on the active reduced ray needed by the exact-line-search drop consumer, recorded as the
owner-side reduced-objective regularity package. -/
lemma reducedObjectiveQuadraticUpperModel_of_activeStage
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasUniformReducedObjectiveQuadraticUpperModel) :
    ∃ M ∈ Set.Ioi (0 : ℝ),
      ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
        ∀ β, 0 ≤ β →
          method.reducedObjective
              ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) ≤
            method.reducedObjective ((method.iterate (i + 1)).2) +
              β * inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) +
              (M / 2) * ‖β • method.direction (i + 1)‖ ^ (2 : ℕ) := by
  let _ := hC2f
  let _ := hC2c
  let _ := hFeasibleSet
  let _ := hBoundedInverse
  simpa [VariableEliminationMethod.hasUniformReducedObjectiveQuadraticUpperModel] using hUpperModel

/-- Helper for Chapter11 Theorem 11.2.2: the analytic frontier is a uniform exact-line-search
reduced-objective drop lower bound in the stable descent-ratio normal form. -/
lemma reducedObjectiveDrop_ge_descentRatioSq_of_activeStage
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
        A * ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
              ‖method.direction (i + 1)‖) ^ (2 : ℕ) ≤
          method.reducedObjective ((method.iterate (i + 1)).2) -
            method.reducedObjective
              ((method.iterate (i + 1)).2 +
                method.stepSize (i + 1) • method.direction (i + 1)) := by
  exact method.reducedObjectiveDrop_ge_descentRatioSq_of_upperModel hFeasibleSet hUpperModel

/-- Helper for Chapter11 Theorem 11.2.2: the analytic frontier is a uniform exact-line-search
drop lower bound in the stable descent-ratio normal form. -/
lemma objectiveDrop_ge_descentRatioSq_of_activeStage
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
        A * ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
              ‖method.direction (i + 1)‖) ^ (2 : ℕ) ≤
          method.objective (method.iterate (i + 1)) -
            method.objective (method.iterate (i + 2)) := by
  rcases method.reducedObjectiveDrop_ge_descentRatioSq_of_activeStage
      hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel with ⟨A, hApos, hDrop⟩
  refine ⟨A, hApos, ?_⟩
  intro i hk hactive
  -- Transport the reduced-objective decrease on the accepted Step 4 update back to the
  -- recorded objective drop of the iterate sequence.
  calc
    A * ((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
          ‖method.direction (i + 1)‖) ^ (2 : ℕ)
        ≤ method.reducedObjective ((method.iterate (i + 1)).2) -
            method.reducedObjective
              ((method.iterate (i + 1)).2 + method.stepSize (i + 1) • method.direction (i + 1)) :=
          hDrop i hk hactive
    _ = method.objective (method.iterate (i + 1)) -
          method.objective (method.iterate (i + 2)) := by
          symm
          exact method.objectiveDrop_eq_reducedObjectiveDrop_of_activeStage hk hactive

/-- Helper for Chapter11 Theorem 11.2.2: a uniform exact-line-search decrease estimate on the
shifted reduced-gradient tail reduces the remaining argument to finite-sum bookkeeping. -/
lemma objectiveDrop_ge_reducedGradientNormSq_mul_reducedDirectionCosineSq
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound) :
    ∃ A ∈ Set.Ioi (0 : ℝ),
      ∀ i, 1 ≤ i + 1 → method.active (i + 2) →
        A * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) *
            (method.reducedDirectionCosine (i + 1)) ^ (2 : ℕ) ≤
          method.objective (method.iterate (i + 1)) -
            method.objective (method.iterate (i + 2)) := by
  rcases method.objectiveDrop_ge_descentRatioSq_of_activeStage
      hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel with
    ⟨A, hApos, hDrop⟩
  refine ⟨A, hApos, ?_⟩
  intro i hk hactive
  -- Rewrite the scalar descent ratio into the public cosine-normalized form only at the end.
  calc
    A * ‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) *
          (method.reducedDirectionCosine (i + 1)) ^ (2 : ℕ)
        = A *
            (‖method.reducedGradient (i + 1)‖ ^ (2 : ℕ) *
              (method.reducedDirectionCosine (i + 1)) ^ (2 : ℕ)) := by
              ring
    _ = A *
          (((- inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1))) /
              ‖method.direction (i + 1)‖) ^ (2 : ℕ)) := by
            rw [method.reducedDirectionCosine_sq_mul_reducedGradientNorm_sq_eq_descentRatio_sq
              hactive]
    _ ≤ method.objective (method.iterate (i + 1)) -
          method.objective (method.iterate (i + 2)) := hDrop i hk hactive

/-- Helper for Chapter11 Theorem 11.2.2: in the non-`atBot` branch, the first remaining step is
to show that the shifted reduced-gradient norms have `liminf` equal to `0`. -/
lemma liminf_reducedGradientNorm_tail_eq_zero_of_not_objective_tendsto_atBot
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound)
    (hActive : ∀ k, 1 ≤ k → method.active k)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    liminf (fun k : ℕ ↦ ‖method.reducedGradient (k + 1)‖) atTop = 0 := by
  let gradNorm : ℕ → ℝ := fun k ↦ ‖method.reducedGradient (k + 1)‖
  let cosineSq : ℕ → ℝ := fun k ↦ (method.reducedDirectionCosine (k + 1)) ^ (2 : ℕ)
  let drop : ℕ → ℝ := fun i ↦
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
  rcases method.objectiveDropPartialSums_bddAbove_of_notAtBot hActive hObjective with ⟨B, hB⟩
  rcases
      method.objectiveDrop_ge_reducedGradientNormSq_mul_reducedDirectionCosineSq
        hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel with
    ⟨A, hApos, hDropLower⟩
  by_contra hLiminf
  have hDropNonneg : ∀ i, 0 ≤ drop i := by
    intro i
    -- The exact line search strictly decreases the objective at each continuing stage.
    dsimp [drop]
    exact sub_nonneg.mpr (method.objectiveStrictDecrease_succ hActive i).le
  have hCosineSqNonneg : ∀ i, 0 ≤ cosineSq i := by
    intro i
    -- Each squared cosine term is nonnegative.
    dsimp [cosineSq]
    positivity
  have hLiminfNonneg : 0 ≤ liminf gradNorm atTop := by
    let gradNN : ℕ → NNReal := fun k ↦ ⟨gradNorm k, by dsimp [gradNorm]; exact norm_nonneg _⟩
    have hToReal :
        liminf gradNorm atTop = ((liminf gradNN atTop : NNReal) : ℝ) := by
      change Filter.liminf (fun k : ℕ ↦ ((gradNN k : NNReal) : ℝ)) atTop =
        ((Filter.liminf gradNN atTop : NNReal) : ℝ)
      exact NNReal.toReal_liminf
    -- Transport the tail norms into `NNReal`, where `liminf` is manifestly nonnegative.
    rw [hToReal]
    exact NNReal.coe_nonneg _
  have hLiminfPos : 0 < liminf gradNorm atTop := by
    have hLiminfNe : 0 ≠ liminf gradNorm atTop := by
      intro hZero
      exact hLiminf (by simpa [gradNorm] using hZero.symm)
    exact lt_of_le_of_ne hLiminfNonneg hLiminfNe
  let ε : ℝ := liminf gradNorm atTop / 2
  have hεpos : 0 < ε := by
    -- Cut the positive `liminf` in half to get an eventual uniform lower bound.
    dsimp [ε]
    linarith
  have hEventuallyGradLower : ∀ᶠ k : ℕ in atTop, ε < gradNorm k := by
    have hGradBounded :
        Filter.IsBoundedUnder (· ≥ ·) atTop gradNorm :=
      Filter.isBoundedUnder_of_eventually_ge <|
        Filter.Eventually.of_forall fun k ↦ by
          dsimp [gradNorm]
          exact norm_nonneg _
    exact Filter.eventually_lt_of_lt_liminf (by
      dsimp [ε]
      linarith) hGradBounded
  rcases Filter.eventually_atTop.1 hEventuallyGradLower with ⟨K, hK⟩
  have hScaledTailLe :
      ∀ i, K ≤ i → A * ε ^ (2 : ℕ) * cosineSq i ≤ drop i := by
    intro i hi
    have hiGrad : ε < gradNorm i := hK i hi
    have hNormSq : ε ^ (2 : ℕ) ≤ gradNorm i ^ (2 : ℕ) := by
      have hεnonneg : 0 ≤ ε := le_of_lt hεpos
      nlinarith
    have hScaledNorm :
        A * ε ^ (2 : ℕ) ≤ A * gradNorm i ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hNormSq (le_of_lt hApos)
    have hScale :
        A * ε ^ (2 : ℕ) * cosineSq i ≤
          A * gradNorm i ^ (2 : ℕ) * cosineSq i := by
      exact mul_le_mul_of_nonneg_right hScaledNorm (hCosineSqNonneg i)
    have hk : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hactive : method.active (i + 2) :=
      hActive (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    -- Replace the tail terms by the uniform exact-step drop lower bound.
    dsimp [gradNorm, cosineSq, drop] at hScale ⊢
    exact le_trans hScale (hDropLower i hk hactive)
  have hBnonneg : 0 ≤ B := by
    have hSumNonneg :
        0 ≤ Finset.sum (Finset.range 1) drop := by
      exact Finset.sum_nonneg fun i _ ↦ hDropNonneg i
    linarith [hB 0, hSumNonneg]
  have hScalePos : 0 < A * ε ^ (2 : ℕ) := by
    have hApos' : 0 < A := hApos
    positivity
  let C : ℝ := Finset.sum (Finset.range K) cosineSq + B / (A * ε ^ (2 : ℕ))
  have hPartialBound :
      ∀ N : ℕ, Finset.sum (Finset.range (N + 1)) cosineSq ≤ C := by
    intro N
    by_cases hNK : N < K
    · have hSubset : Finset.range (N + 1) ⊆ Finset.range K := by
        intro n hn
        have hn' : n < N + 1 := by
          simpa using hn
        have hlt : n < K := lt_of_lt_of_le hn' (Nat.succ_le_of_lt hNK)
        simpa using hlt
      have hPrefix :
          Finset.sum (Finset.range (N + 1)) cosineSq ≤
            Finset.sum (Finset.range K) cosineSq := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hSubset fun i _ _ ↦ hCosineSqNonneg i
      have hTailNonneg : 0 ≤ B / (A * ε ^ (2 : ℕ)) := by
        exact div_nonneg hBnonneg hScalePos.le
      dsimp [C]
      linarith
    · have hKN1 : K ≤ N + 1 := by
        exact le_trans (Nat.le_of_not_gt hNK) (Nat.le_succ N)
      have hSplitCos :
          Finset.sum (Finset.range (N + 1)) cosineSq =
            Finset.sum (Finset.range K) cosineSq +
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) := by
        calc
          Finset.sum (Finset.range (N + 1)) cosineSq
              = Finset.sum (Finset.range (K + (N + 1 - K))) cosineSq := by
                  rw [Nat.add_sub_of_le hKN1]
          _ = Finset.sum (Finset.range K) cosineSq +
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (K + j)) := by
                  rw [Finset.sum_range_add]
          _ = Finset.sum (Finset.range K) cosineSq +
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) := by
                  congr 2
                  funext j
                  rw [Nat.add_comm]
      have hShiftedDropBound :
          Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) ≤ B := by
        have hPrefixNonneg : 0 ≤ Finset.sum (Finset.range K) drop := by
          exact Finset.sum_nonneg fun i _ ↦ hDropNonneg i
        have hSplitDrop :
            Finset.sum (Finset.range (N + 1)) drop =
              Finset.sum (Finset.range K) drop +
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) := by
          calc
            Finset.sum (Finset.range (N + 1)) drop
                = Finset.sum (Finset.range (K + (N + 1 - K))) drop := by
                    rw [Nat.add_sub_of_le hKN1]
            _ = Finset.sum (Finset.range K) drop +
                  Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (K + j)) := by
                    rw [Finset.sum_range_add]
            _ = Finset.sum (Finset.range K) drop +
                  Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) := by
                    congr 2
                    funext j
                    rw [Nat.add_comm]
        have hFullBound :
            Finset.sum (Finset.range K) drop +
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) ≤ B := by
          rw [← hSplitDrop]
          exact hB N
        linarith
      have hScaledTailBound :
          A * ε ^ (2 : ℕ) *
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) ≤
            B := by
        have hSumLe :
            Finset.sum (Finset.range (N + 1 - K))
                (fun j ↦ A * ε ^ (2 : ℕ) * cosineSq (j + K)) ≤
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) := by
          exact Finset.sum_le_sum fun j hj ↦ hScaledTailLe (j + K) (by omega)
        have hFactor :
            Finset.sum (Finset.range (N + 1 - K))
                (fun j ↦ A * ε ^ (2 : ℕ) * cosineSq (j + K)) =
              A * ε ^ (2 : ℕ) *
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) := by
          simpa [mul_assoc] using
            (Finset.mul_sum
              (Finset.range (N + 1 - K))
              (fun j ↦ cosineSq (j + K))
              (A * ε ^ (2 : ℕ))).symm
        rw [hFactor] at hSumLe
        exact le_trans hSumLe hShiftedDropBound
      have hTailBound :
          Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) ≤
            B / (A * ε ^ (2 : ℕ)) := by
        exact (le_div_iff₀ hScalePos).2 (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hScaledTailBound)
      dsimp [C]
      rw [hSplitCos]
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hTailBound (Finset.sum (Finset.range K) cosineSq)
  have hTailCosine :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range (N + 1)) cosineSq) atTop atTop := by
    simpa [cosineSq] using method.tailReducedDirectionCosineSqPartialSumsDiverge hCosine
  rw [Filter.tendsto_atTop_atTop] at hTailCosine
  obtain ⟨N, hLarge⟩ := hTailCosine (C + 1)
  have hUpper : Finset.sum (Finset.range (N + 1)) cosineSq ≤ C := hPartialBound N
  have hLower : C + 1 ≤ Finset.sum (Finset.range (N + 1)) cosineSq := hLarge N le_rfl
  linarith

/-- Helper for Chapter11 Theorem 11.2.2: in the non-`atBot` branch, the shifted Algorithm 11.2.1
Step 2 stationarity residual tail has `liminf` equal to `0`. -/
lemma liminf_stepTwoResidual_tail_eq_zero_of_not_objective_tendsto_atBot
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound)
    (hActive : ∀ k, 1 ≤ k → method.active k)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    liminf (fun k : ℕ ↦ ‖method.stepTwoStationarityResidualAt (k + 1)‖) atTop = 0 := by
  -- Apply the general eventual-equality transfer lemma to the shifted reduced-gradient tail.
  exact liminf_eq_zero_of_eventuallyEq
    (Filter.Eventually.of_forall
      (method.stepTwoStationarityResidualNorm_eq_reducedGradientNorm_succ hActive))
    (method.liminf_reducedGradientNorm_tail_eq_zero_of_not_objective_tendsto_atBot
      hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel hActive hCosine
      hObjective)

/-- Helper for Chapter11 Theorem 11.2.2: removing the harmless one-step shift does not change
the `liminf = 0` conclusion for the Algorithm 11.2.1 Step 2 stationarity residual norms. -/
lemma liminf_stepTwoStationarityResidualNorm_eq_zero_of_tail
    (method : Method)
    (hTail :
      liminf (fun k : ℕ ↦ ‖method.stepTwoStationarityResidualAt (k + 1)‖) atTop = 0) :
    liminf (fun k : ℕ ↦ ‖method.stepTwoStationarityResidualAt k‖) atTop = 0 := by
  -- Remove the harmless one-step shift with the canonical `liminf` tail-invariance theorem.
  simpa using (Filter.liminf_nat_add
    (fun k : ℕ ↦ ‖method.stepTwoStationarityResidualAt k‖) 1).symm.trans hTail

/-- Helper for Chapter11 Theorem 11.2.2: at every active feasible iterate, the source
pseudoinverse multiplier satisfies the normal equation for `constraintGramAt`. -/
lemma constraintGram_mul_sourceMultiplier_eq_gradAction_of_active
    (method : Method)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    Matrix.toEuclideanLin
        (method.constraintGramAt (method.iterate k))
        (method.sourceMultiplierAt k) =
      Matrix.toEuclideanLin
          (method.basicConstraintJacobianTransposeAt (method.iterate k)).transpose
          (partialGradientB (fun xB xN ↦ method.objective (xB, xN))
            (method.iterate k).1 (method.iterate k).2) +
        Matrix.toEuclideanLin
          (method.nonbasicConstraintJacobianTransposeAt (method.iterate k)).transpose
          (partialGradientN (fun xB xN ↦ method.objective (xB, xN))
            (method.iterate k).1 (method.iterate k).2) := by
  let x := method.iterate k
  let gradObjectiveAtX :=
    Matrix.toEuclideanLin
        (method.basicConstraintJacobianTransposeAt x).transpose
        (partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2) +
      Matrix.toEuclideanLin
        (method.nonbasicConstraintJacobianTransposeAt x).transpose
        (partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2)
  rcases hBoundedInverse with ⟨C, hC, hInverse⟩
  have hFeasible : x ∈ method.feasibleSet := by
    -- The bounded-inverse hypothesis applies because every active iterate stays feasible.
    simpa [x] using method.feasible k hk hactive
  have hDet :
      IsUnit (Matrix.det (method.constraintGramAt x)) := by
    exact (hInverse x hFeasible).1
  rw [VariableEliminationMethod.sourceMultiplierAt]
  have hCompose :
      Matrix.toEuclideanLin
          (method.constraintGramAt x)
          (Matrix.toEuclideanLin ((method.constraintGramAt x)⁻¹) gradObjectiveAtX) =
        Matrix.toEuclideanLin
          (method.constraintGramAt x * (method.constraintGramAt x)⁻¹)
          gradObjectiveAtX := by
    let eBasis := (EuclideanSpace.basisFun (Fin basicDim) ℝ).toBasis
    -- Compose the Gram action with its inverse once before cancelling the inverse matrix.
    simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal, eBasis] using
      (Matrix.toLin_mul_apply
        eBasis
        eBasis
        eBasis
        (method.constraintGramAt x)
        ((method.constraintGramAt x)⁻¹)
        gradObjectiveAtX).symm
  rw [hCompose, Matrix.mul_nonsing_inv _ hDet]
  simpa [x, gradObjectiveAtX, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Helper for Chapter11 Theorem 11.2.2: the source residual is orthogonal, blockwise, to every
Jacobian correction vector coming from a multiplier increment. -/
lemma sourceResidualOrthogonalBlockCorrection_of_active
    (method : Method)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    ∀ δlam : BasicPoint,
      inner ℝ (method.sourceStationarityResidualAt k).1
          (Matrix.toEuclideanLin
            (method.basicConstraintJacobianTransposeAt (method.iterate k))
            δlam) +
        inner ℝ (method.sourceStationarityResidualAt k).2
          (Matrix.toEuclideanLin
            (method.nonbasicConstraintJacobianTransposeAt (method.iterate k))
            δlam) = 0 := by
  intro δlam
  let x := method.iterate k
  let ABt := method.basicConstraintJacobianTransposeAt x
  let ANt := method.nonbasicConstraintJacobianTransposeAt x
  let AB := ABt.transpose
  let AN := ANt.transpose
  let gB := partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2
  let gN := partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2
  let lam := method.sourceMultiplierAt k
  let eB := (EuclideanSpace.basisFun (Fin basicDim) ℝ).toBasis
  let eN := (EuclideanSpace.basisFun (Fin nonbasicDim) ℝ).toBasis
  have hComposeBasic (v : BasicPoint) :
      Matrix.toEuclideanLin AB (Matrix.toEuclideanLin ABt v) =
        Matrix.toEuclideanLin (AB * ABt) v := by
    -- Compose the basic Jacobian block with its transpose once at the matrix level.
    simpa [AB, ABt, Matrix.toEuclideanLin_eq_toLin_orthonormal, eB] using
      (Matrix.toLin_mul_apply eB eB eB AB ABt v).symm
  have hComposeNonbasic (v : BasicPoint) :
      Matrix.toEuclideanLin AN (Matrix.toEuclideanLin ANt v) =
        Matrix.toEuclideanLin (AN * ANt) v := by
    -- Do the same matrix-level composition for the nonbasic block.
    simpa [AN, ANt, Matrix.toEuclideanLin_eq_toLin_orthonormal, eB, eN] using
      (Matrix.toLin_mul_apply eB eN eB AN ANt v).symm
  have hGram :
      Matrix.toEuclideanLin (method.constraintGramAt x) lam =
        Matrix.toEuclideanLin (AB * ABt) lam +
          Matrix.toEuclideanLin (AN * ANt) lam := by
    -- Expand the Gram matrix into the sum of its basic and nonbasic block contributions.
    apply WithLp.ofLp_injective
    simp [VariableEliminationMethod.constraintGramAt, x, AB, ABt, AN, ANt,
      Matrix.ofLp_toLpLin]
  have hNormalInner :
      inner ℝ
          (Matrix.toEuclideanLin (AB * ABt) lam +
            Matrix.toEuclideanLin (AN * ANt) lam)
          δlam =
        inner ℝ
          (Matrix.toEuclideanLin AB gB + Matrix.toEuclideanLin AN gN)
          δlam := by
    -- Pair the normal equation with the arbitrary multiplier increment `δlam`.
    simpa [x, AB, ABt, AN, ANt, gB, gN, lam, hGram] using
      congrArg
        (fun v : BasicPoint ↦ inner ℝ v δlam)
        (method.constraintGram_mul_sourceMultiplier_eq_gradAction_of_active
          hBoundedInverse hk hactive)
  have hBasicGrad :
      inner ℝ gB (Matrix.toEuclideanLin ABt δlam) =
        inner ℝ (Matrix.toEuclideanLin AB gB) δlam := by
    -- Move the basic transpose block across the inner product.
    calc
      inner ℝ gB (Matrix.toEuclideanLin ABt δlam)
          = inner ℝ (Matrix.toEuclideanLin ABt δlam) gB := by
              rw [real_inner_comm]
      _ = inner ℝ δlam (Matrix.toEuclideanLin AB gB) := by
            simpa [AB, ABt] using
              inner_toEuclideanLin_transpose_apply AB δlam gB
      _ = inner ℝ (Matrix.toEuclideanLin AB gB) δlam := by
            rw [real_inner_comm]
  have hNonbasicGrad :
      inner ℝ gN (Matrix.toEuclideanLin ANt δlam) =
        inner ℝ (Matrix.toEuclideanLin AN gN) δlam := by
    -- Repeat the same transpose transfer for the nonbasic block.
    calc
      inner ℝ gN (Matrix.toEuclideanLin ANt δlam)
          = inner ℝ (Matrix.toEuclideanLin ANt δlam) gN := by
              rw [real_inner_comm]
      _ = inner ℝ δlam (Matrix.toEuclideanLin AN gN) := by
            simpa [AN, ANt] using
              inner_toEuclideanLin_transpose_apply AN δlam gN
      _ = inner ℝ (Matrix.toEuclideanLin AN gN) δlam := by
            rw [real_inner_comm]
  have hBasicCorrection :
      inner ℝ (Matrix.toEuclideanLin ABt lam) (Matrix.toEuclideanLin ABt δlam) =
        inner ℝ (Matrix.toEuclideanLin (AB * ABt) lam) δlam := by
    -- The basic correction term is exactly the Gram-action contribution on `lam`.
    calc
      inner ℝ (Matrix.toEuclideanLin ABt lam) (Matrix.toEuclideanLin ABt δlam)
          = inner ℝ (Matrix.toEuclideanLin ABt δlam) (Matrix.toEuclideanLin ABt lam) := by
              rw [real_inner_comm]
      _ = inner ℝ δlam (Matrix.toEuclideanLin AB (Matrix.toEuclideanLin ABt lam)) := by
            simpa [AB, ABt] using
              inner_toEuclideanLin_transpose_apply AB δlam
                (Matrix.toEuclideanLin ABt lam)
      _ = inner ℝ δlam (Matrix.toEuclideanLin (AB * ABt) lam) := by
            rw [hComposeBasic]
      _ = inner ℝ (Matrix.toEuclideanLin (AB * ABt) lam) δlam := by
            rw [real_inner_comm]
  have hNonbasicCorrection :
      inner ℝ (Matrix.toEuclideanLin ANt lam) (Matrix.toEuclideanLin ANt δlam) =
        inner ℝ (Matrix.toEuclideanLin (AN * ANt) lam) δlam := by
    -- The nonbasic correction term gives the remaining Gram contribution.
    calc
      inner ℝ (Matrix.toEuclideanLin ANt lam) (Matrix.toEuclideanLin ANt δlam)
          = inner ℝ (Matrix.toEuclideanLin ANt δlam) (Matrix.toEuclideanLin ANt lam) := by
              rw [real_inner_comm]
      _ = inner ℝ δlam (Matrix.toEuclideanLin AN (Matrix.toEuclideanLin ANt lam)) := by
            simpa [AN, ANt] using
              inner_toEuclideanLin_transpose_apply AN δlam
                (Matrix.toEuclideanLin ANt lam)
      _ = inner ℝ δlam (Matrix.toEuclideanLin (AN * ANt) lam) := by
            rw [hComposeNonbasic]
      _ = inner ℝ (Matrix.toEuclideanLin (AN * ANt) lam) δlam := by
            rw [real_inner_comm]
  have hBasic :
      inner ℝ (method.sourceStationarityResidualAt k).1 (Matrix.toEuclideanLin ABt δlam) =
        inner ℝ (Matrix.toEuclideanLin AB gB) δlam -
          inner ℝ (Matrix.toEuclideanLin (AB * ABt) lam) δlam := by
    -- Expand the basic source residual and move every Jacobian block to the multiplier side.
    calc
      inner ℝ (method.sourceStationarityResidualAt k).1 (Matrix.toEuclideanLin ABt δlam)
          = inner ℝ (gB - Matrix.toEuclideanLin ABt lam) (Matrix.toEuclideanLin ABt δlam) := by
              simp [VariableEliminationMethod.sourceStationarityResidualAt, x, ABt, gB, lam]
      _ = inner ℝ gB (Matrix.toEuclideanLin ABt δlam) -
            inner ℝ (Matrix.toEuclideanLin ABt lam) (Matrix.toEuclideanLin ABt δlam) := by
              rw [inner_sub_left]
      _ = inner ℝ (Matrix.toEuclideanLin AB gB) δlam -
            inner ℝ (Matrix.toEuclideanLin (AB * ABt) lam) δlam := by
              rw [hBasicGrad, hBasicCorrection]
  have hNonbasic :
      inner ℝ (method.sourceStationarityResidualAt k).2 (Matrix.toEuclideanLin ANt δlam) =
        inner ℝ (Matrix.toEuclideanLin AN gN) δlam -
          inner ℝ (Matrix.toEuclideanLin (AN * ANt) lam) δlam := by
    -- Expand the nonbasic source residual in the same way.
    calc
      inner ℝ (method.sourceStationarityResidualAt k).2 (Matrix.toEuclideanLin ANt δlam)
          = inner ℝ (gN - Matrix.toEuclideanLin ANt lam) (Matrix.toEuclideanLin ANt δlam) := by
              simp [VariableEliminationMethod.sourceStationarityResidualAt, x, ANt, gN, lam]
      _ = inner ℝ gN (Matrix.toEuclideanLin ANt δlam) -
            inner ℝ (Matrix.toEuclideanLin ANt lam) (Matrix.toEuclideanLin ANt δlam) := by
              rw [inner_sub_left]
      _ = inner ℝ (Matrix.toEuclideanLin AN gN) δlam -
            inner ℝ (Matrix.toEuclideanLin (AN * ANt) lam) δlam := by
              rw [hNonbasicGrad, hNonbasicCorrection]
  -- The source residual is orthogonal to every Jacobian-range correction because the source
  -- multiplier satisfies the normal equation.
  calc
    inner ℝ (method.sourceStationarityResidualAt k).1 (Matrix.toEuclideanLin ABt δlam) +
        inner ℝ (method.sourceStationarityResidualAt k).2 (Matrix.toEuclideanLin ANt δlam)
      =
        inner ℝ (Matrix.toEuclideanLin AB gB) δlam -
          inner ℝ (Matrix.toEuclideanLin (AB * ABt) lam) δlam +
            (inner ℝ (Matrix.toEuclideanLin AN gN) δlam -
              inner ℝ (Matrix.toEuclideanLin (AN * ANt) lam) δlam) := by
            rw [hBasic, hNonbasic]
    _ =
        inner ℝ
          (Matrix.toEuclideanLin AB gB + Matrix.toEuclideanLin AN gN)
          δlam -
          inner ℝ
            (Matrix.toEuclideanLin (AB * ABt) lam +
              Matrix.toEuclideanLin (AN * ANt) lam)
            δlam := by
          rw [inner_add_left, inner_add_left]
          ring
    _ = 0 := by
          linarith [hNormalInner]

/-- Helper for Chapter11 Theorem 11.2.2: in the product max norm on `BasicPoint × NonbasicPoint`,
the squared product norm is bounded by the sum of squared block norms. -/
lemma prodNormSq_le_blockNormSqSum
    (x : Point) :
    ‖x‖ ^ (2 : ℕ) ≤ ‖x.1‖ ^ (2 : ℕ) + ‖x.2‖ ^ (2 : ℕ) := by
  -- Reduce the product norm to `max` and split by the block attaining the maximum.
  rw [Prod.norm_def]
  by_cases h : ‖x.1‖ ≤ ‖x.2‖
  · simpa [max_eq_right h] using le_add_of_nonneg_left (sq_nonneg ‖x.1‖)
  · have h' : ‖x.2‖ ≤ ‖x.1‖ := le_of_not_ge h
    simpa [max_eq_left h'] using le_add_of_nonneg_right (sq_nonneg ‖x.2‖)

/-- Helper for Chapter11 Theorem 11.2.2: the sum of squared block norms is controlled by twice
the squared product max norm. -/
lemma blockNormSqSum_le_two_mul_prodNormSq
    (x : Point) :
    ‖x.1‖ ^ (2 : ℕ) + ‖x.2‖ ^ (2 : ℕ) ≤ 2 * ‖x‖ ^ (2 : ℕ) := by
  -- Rewrite the product norm as `max` and use the larger block to dominate both summands.
  rw [Prod.norm_def]
  by_cases h : ‖x.1‖ ≤ ‖x.2‖
  · have hSq : ‖x.1‖ ^ (2 : ℕ) ≤ ‖x.2‖ ^ (2 : ℕ) := by
      nlinarith [h, norm_nonneg x.1, norm_nonneg x.2]
    simp [max_eq_right h]
    nlinarith
  · have h' : ‖x.2‖ ≤ ‖x.1‖ := le_of_not_ge h
    have hSq : ‖x.2‖ ^ (2 : ℕ) ≤ ‖x.1‖ ^ (2 : ℕ) := by
      nlinarith [h', norm_nonneg x.1, norm_nonneg x.2]
    simp [max_eq_left h']
    nlinarith

/-- Helper for Chapter11 Theorem 11.2.2: at every active stage, the source multiplier from the
full Jacobian pseudoinverse gives a stationarity residual controlled by the Step 2 residual up
to a harmless uniform product-norm factor. -/
lemma sourceResidualNorm_le_stepTwoResidualNorm_of_active
    (method : Method)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    ‖method.sourceStationarityResidualAt k‖ ≤ 2 * ‖method.stepTwoStationarityResidualAt k‖ := by
  let x := method.iterate k
  let ABt := method.basicConstraintJacobianTransposeAt x
  let ANt := method.nonbasicConstraintJacobianTransposeAt x
  let gB := partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2
  let gN := partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2
  let δlam := method.sourceMultiplierAt k - method.stepTwoMultiplierAt k
  let corrB := Matrix.toEuclideanLin ABt δlam
  let corrN := Matrix.toEuclideanLin ANt δlam
  have hCorrB :
      corrB =
        Matrix.toEuclideanLin ABt (method.sourceMultiplierAt k) -
          Matrix.toEuclideanLin ABt (method.stepTwoMultiplierAt k) := by
    -- Expand the basic correction through the linearity of `Matrix.toEuclideanLin`.
    dsimp [corrB, δlam]
    simpa using
      (Matrix.toEuclideanLin ABt).map_sub
        (method.sourceMultiplierAt k)
        (method.stepTwoMultiplierAt k)
  have hCorrN :
      corrN =
        Matrix.toEuclideanLin ANt (method.sourceMultiplierAt k) -
          Matrix.toEuclideanLin ANt (method.stepTwoMultiplierAt k) := by
    -- Expand the nonbasic correction in the same linear form.
    dsimp [corrN, δlam]
    simpa using
      (Matrix.toEuclideanLin ANt).map_sub
        (method.sourceMultiplierAt k)
        (method.stepTwoMultiplierAt k)
  have hBasicDecomp :
      (method.stepTwoStationarityResidualAt k).1 =
        (method.sourceStationarityResidualAt k).1 + corrB := by
    -- Rewrite the basic block by separating the multiplier gap `δlam`.
    calc
      (method.stepTwoStationarityResidualAt k).1
          = gB - Matrix.toEuclideanLin ABt (method.stepTwoMultiplierAt k) := by
              simp [VariableEliminationMethod.stepTwoStationarityResidualAt, x, ABt, gB]
      _ = (gB - Matrix.toEuclideanLin ABt (method.sourceMultiplierAt k)) + corrB := by
            rw [hCorrB]
            abel
      _ = (method.sourceStationarityResidualAt k).1 + corrB := by
            simp [VariableEliminationMethod.sourceStationarityResidualAt, x, ABt, gB]
  have hNonbasicDecomp :
      (method.stepTwoStationarityResidualAt k).2 =
        (method.sourceStationarityResidualAt k).2 + corrN := by
    -- The nonbasic block admits the same correction decomposition.
    calc
      (method.stepTwoStationarityResidualAt k).2
          = gN - Matrix.toEuclideanLin ANt (method.stepTwoMultiplierAt k) := by
              simp [VariableEliminationMethod.stepTwoStationarityResidualAt, x, ANt, gN]
      _ = (gN - Matrix.toEuclideanLin ANt (method.sourceMultiplierAt k)) + corrN := by
            rw [hCorrN]
            abel
      _ = (method.sourceStationarityResidualAt k).2 + corrN := by
            simp [VariableEliminationMethod.sourceStationarityResidualAt, x, ANt, gN]
  have hOrth :
      inner ℝ (method.sourceStationarityResidualAt k).1 corrB +
        inner ℝ (method.sourceStationarityResidualAt k).2 corrN = 0 := by
    -- The source residual is orthogonal to the Jacobian correction generated by `δlam`.
    simpa [x, ABt, ANt, δlam, corrB, corrN] using
      method.sourceResidualOrthogonalBlockCorrection_of_active
        hBoundedInverse hk hactive δlam
  have hBlockSq :
      ‖(method.sourceStationarityResidualAt k).1‖ ^ (2 : ℕ) +
          ‖(method.sourceStationarityResidualAt k).2‖ ^ (2 : ℕ) ≤
        ‖(method.stepTwoStationarityResidualAt k).1‖ ^ (2 : ℕ) +
          ‖(method.stepTwoStationarityResidualAt k).2‖ ^ (2 : ℕ) := by
    -- Expand both block norms after the orthogonal correction decomposition.
    rw [hBasicDecomp, hNonbasicDecomp, norm_add_sq_real, norm_add_sq_real]
    nlinarith [hOrth, sq_nonneg ‖corrB‖, sq_nonneg ‖corrN‖]
  have hSourceSq :
      ‖method.sourceStationarityResidualAt k‖ ^ (2 : ℕ) ≤
        ‖(method.sourceStationarityResidualAt k).1‖ ^ (2 : ℕ) +
          ‖(method.sourceStationarityResidualAt k).2‖ ^ (2 : ℕ) :=
    prodNormSq_le_blockNormSqSum (method.sourceStationarityResidualAt k)
  have hStepTwoSq :
      ‖(method.stepTwoStationarityResidualAt k).1‖ ^ (2 : ℕ) +
          ‖(method.stepTwoStationarityResidualAt k).2‖ ^ (2 : ℕ) ≤
        2 * ‖method.stepTwoStationarityResidualAt k‖ ^ (2 : ℕ) :=
    blockNormSqSum_le_two_mul_prodNormSq (method.stepTwoStationarityResidualAt k)
  have hSq :
      ‖method.sourceStationarityResidualAt k‖ ^ (2 : ℕ) ≤
        4 * ‖method.stepTwoStationarityResidualAt k‖ ^ (2 : ℕ) := by
    -- Sandwich the blockwise Euclidean estimate between the two product-norm comparisons.
    nlinarith [hSourceSq, hBlockSq, hStepTwoSq]
  -- Finish at the target product norm after the square comparison.
  nlinarith [hSq, norm_nonneg (method.sourceStationarityResidualAt k),
    norm_nonneg (method.stepTwoStationarityResidualAt k)]

/-- Helper for Chapter11 Theorem 11.2.2: in the non-`atBot` branch, the shifted source
stationarity residual tail also has `liminf` equal to `0`. -/
lemma liminf_sourceResidual_tail_eq_zero_of_not_objective_tendsto_atBot
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound)
    (hActive : ∀ k, 1 ≤ k → method.active k)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    liminf (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt (k + 1)‖) atTop = 0 := by
  let sourceNorm : ℕ → ℝ := fun k ↦ ‖method.sourceStationarityResidualAt (k + 1)‖
  let stepTwoNorm : ℕ → ℝ := fun k ↦ ‖method.stepTwoStationarityResidualAt (k + 1)‖
  have hStepTwoTail :
      liminf stepTwoNorm atTop = 0 := by
    -- First reduce the source tail to the already-proved shifted Step 2 tail theorem.
    simpa [stepTwoNorm] using
      method.liminf_stepTwoResidual_tail_eq_zero_of_not_objective_tendsto_atBot
        hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel hActive hCosine
        hObjective
  by_contra hSourceTail
  have hSourceLiminfNonneg : 0 ≤ liminf sourceNorm atTop := by
    let sourceNN : ℕ → NNReal := fun k ↦ ⟨sourceNorm k, by
      dsimp [sourceNorm]
      exact norm_nonneg _⟩
    have hToReal :
        liminf sourceNorm atTop = ((liminf sourceNN atTop : NNReal) : ℝ) := by
      change Filter.liminf (fun k : ℕ ↦ ((sourceNN k : NNReal) : ℝ)) atTop =
        ((Filter.liminf sourceNN atTop : NNReal) : ℝ)
      exact NNReal.toReal_liminf
    -- Norms are nonnegative, so the shifted source-tail `liminf` is also nonnegative.
    rw [hToReal]
    exact NNReal.coe_nonneg _
  have hSourceLiminfPos : 0 < liminf sourceNorm atTop := by
    have hSourceNe : liminf sourceNorm atTop ≠ 0 := by
      intro hZero
      exact hSourceTail (by simpa [sourceNorm] using hZero)
    exact lt_of_le_of_ne hSourceLiminfNonneg (Ne.symm hSourceNe)
  let ε : ℝ := liminf sourceNorm atTop / 2
  have hεpos : 0 < ε := by
    -- Cut the positive source-tail `liminf` in half to get an eventual uniform lower bound.
    dsimp [ε]
    linarith
  have hEventuallySourceNonneg :
      ∀ᶠ k : ℕ in atTop, (0 : ℝ) ≤ sourceNorm k :=
    Filter.Eventually.of_forall fun k ↦ by
      simpa [sourceNorm] using norm_nonneg (method.sourceStationarityResidualAt (k + 1))
  have hSourceLowerBounded :
      Filter.IsBoundedUnder (· ≥ ·) atTop sourceNorm :=
    Filter.isBoundedUnder_of_eventually_ge hEventuallySourceNonneg
  have hEventuallySourceLower :
      ∀ᶠ k : ℕ in atTop, ε < sourceNorm k := by
    -- A positive `liminf` forces the whole shifted source tail to stay uniformly above `ε`.
    exact Filter.eventually_lt_of_lt_liminf (by
      dsimp [ε]
      linarith) hSourceLowerBounded
  have hEventuallyStepTwoLower :
      ∀ᶠ k : ℕ in atTop, ε / 2 ≤ stepTwoNorm k := by
    filter_upwards [hEventuallySourceLower] with k hk
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hactive : method.active (k + 1) := hActive (k + 1) hk1
    have hCompare :
        sourceNorm k ≤ 2 * stepTwoNorm k := by
      -- Transfer the pointwise source-vs-Step-2 residual comparison to the shifted tail.
      dsimp [sourceNorm, stepTwoNorm]
      simpa using
        method.sourceResidualNorm_le_stepTwoResidualNorm_of_active
          hBoundedInverse hk1 hactive
    have hStepTwoNonneg : 0 ≤ stepTwoNorm k := by
      simpa [stepTwoNorm] using
        (norm_nonneg (method.stepTwoStationarityResidualAt (k + 1)))
    nlinarith
  let gradNorm : ℕ → ℝ := fun k ↦ ‖method.reducedGradient (k + 1)‖
  let cosineSq : ℕ → ℝ := fun k ↦ (method.reducedDirectionCosine (k + 1)) ^ (2 : ℕ)
  let drop : ℕ → ℝ := fun i ↦
    method.objective (method.iterate (i + 1)) - method.objective (method.iterate (i + 2))
  rcases method.objectiveDropPartialSums_bddAbove_of_notAtBot hActive hObjective with ⟨B, hB⟩
  rcases
      method.objectiveDrop_ge_reducedGradientNormSq_mul_reducedDirectionCosineSq
        hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel with
    ⟨A, hApos, hDropLower⟩
  have hDropNonneg : ∀ i, 0 ≤ drop i := by
    intro i
    -- The exact line search strictly decreases the objective at each continuing stage.
    dsimp [drop]
    exact sub_nonneg.mpr (method.objectiveStrictDecrease_succ hActive i).le
  have hCosineSqNonneg : ∀ i, 0 ≤ cosineSq i := by
    intro i
    -- Each squared cosine term is nonnegative.
    dsimp [cosineSq]
    positivity
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by
    -- The transferred Step 2 lower bound stays strictly positive.
    dsimp [δ, ε]
    linarith
  have hEventuallyGradLower : ∀ᶠ k : ℕ in atTop, δ ≤ gradNorm k := by
    filter_upwards [hEventuallyStepTwoLower] with k hk
    -- Rewrite the Step 2 residual norm tail to the reduced-gradient norm tail.
    dsimp [stepTwoNorm] at hk
    rw [method.stepTwoStationarityResidualNorm_eq_reducedGradientNorm_succ hActive k] at hk
    simpa [gradNorm, δ] using hk
  rcases Filter.eventually_atTop.1 hEventuallyGradLower with ⟨K, hK⟩
  have hScaledTailLe :
      ∀ i, K ≤ i → A * δ ^ (2 : ℕ) * cosineSq i ≤ drop i := by
    intro i hi
    have hiGrad : δ ≤ gradNorm i := hK i hi
    have hNormSq : δ ^ (2 : ℕ) ≤ gradNorm i ^ (2 : ℕ) := by
      have hδnonneg : 0 ≤ δ := le_of_lt hδpos
      nlinarith
    have hScaledNorm :
        A * δ ^ (2 : ℕ) ≤ A * gradNorm i ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hNormSq (le_of_lt hApos)
    have hScale :
        A * δ ^ (2 : ℕ) * cosineSq i ≤
          A * gradNorm i ^ (2 : ℕ) * cosineSq i := by
      exact mul_le_mul_of_nonneg_right hScaledNorm (hCosineSqNonneg i)
    have hk : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hactive : method.active (i + 2) :=
      hActive (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
    -- Replace the tail terms by the uniform exact-step drop lower bound.
    dsimp [gradNorm, cosineSq, drop] at hScale ⊢
    exact le_trans hScale (hDropLower i hk hactive)
  have hBnonneg : 0 ≤ B := by
    have hSumNonneg :
        0 ≤ Finset.sum (Finset.range 1) drop := by
      exact Finset.sum_nonneg fun i _ ↦ hDropNonneg i
    linarith [hB 0, hSumNonneg]
  have hScalePos : 0 < A * δ ^ (2 : ℕ) := by
    have hApos' : 0 < A := hApos
    positivity
  let C : ℝ := Finset.sum (Finset.range K) cosineSq + B / (A * δ ^ (2 : ℕ))
  have hPartialBound :
      ∀ N : ℕ, Finset.sum (Finset.range (N + 1)) cosineSq ≤ C := by
    intro N
    by_cases hNK : N < K
    · have hSubset : Finset.range (N + 1) ⊆ Finset.range K := by
        intro n hn
        have hn' : n < N + 1 := by
          simpa using hn
        have hlt : n < K := lt_of_lt_of_le hn' (Nat.succ_le_of_lt hNK)
        simpa using hlt
      have hPrefix :
          Finset.sum (Finset.range (N + 1)) cosineSq ≤
            Finset.sum (Finset.range K) cosineSq := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hSubset fun i _ _ ↦ hCosineSqNonneg i
      have hTailNonneg : 0 ≤ B / (A * δ ^ (2 : ℕ)) := by
        exact div_nonneg hBnonneg hScalePos.le
      dsimp [C]
      linarith
    · have hKN1 : K ≤ N + 1 := by
        exact le_trans (Nat.le_of_not_gt hNK) (Nat.le_succ N)
      have hSplitCos :
          Finset.sum (Finset.range (N + 1)) cosineSq =
            Finset.sum (Finset.range K) cosineSq +
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) := by
        calc
          Finset.sum (Finset.range (N + 1)) cosineSq
              = Finset.sum (Finset.range (K + (N + 1 - K))) cosineSq := by
                  rw [Nat.add_sub_of_le hKN1]
          _ = Finset.sum (Finset.range K) cosineSq +
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (K + j)) := by
                  rw [Finset.sum_range_add]
          _ = Finset.sum (Finset.range K) cosineSq +
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) := by
                  congr 2
                  funext j
                  rw [Nat.add_comm]
      have hShiftedDropBound :
          Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) ≤ B := by
        have hPrefixNonneg : 0 ≤ Finset.sum (Finset.range K) drop := by
          exact Finset.sum_nonneg fun i _ ↦ hDropNonneg i
        have hSplitDrop :
            Finset.sum (Finset.range (N + 1)) drop =
              Finset.sum (Finset.range K) drop +
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) := by
          calc
            Finset.sum (Finset.range (N + 1)) drop
                = Finset.sum (Finset.range (K + (N + 1 - K))) drop := by
                    rw [Nat.add_sub_of_le hKN1]
            _ = Finset.sum (Finset.range K) drop +
                  Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (K + j)) := by
                    rw [Finset.sum_range_add]
            _ = Finset.sum (Finset.range K) drop +
                  Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) := by
                    congr 2
                    funext j
                    rw [Nat.add_comm]
        have hFullBound :
            Finset.sum (Finset.range K) drop +
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) ≤ B := by
          rw [← hSplitDrop]
          exact hB N
        linarith
      have hScaledTailBound :
          A * δ ^ (2 : ℕ) *
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) ≤
            B := by
        have hSumLe :
            Finset.sum (Finset.range (N + 1 - K))
                (fun j ↦ A * δ ^ (2 : ℕ) * cosineSq (j + K)) ≤
              Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ drop (j + K)) := by
          exact Finset.sum_le_sum fun j hj ↦ hScaledTailLe (j + K) (by omega)
        have hFactor :
            Finset.sum (Finset.range (N + 1 - K))
                (fun j ↦ A * δ ^ (2 : ℕ) * cosineSq (j + K)) =
              A * δ ^ (2 : ℕ) *
                Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) := by
          simpa [mul_assoc] using
            (Finset.mul_sum
              (Finset.range (N + 1 - K))
              (fun j ↦ cosineSq (j + K))
              (A * δ ^ (2 : ℕ))).symm
        rw [hFactor] at hSumLe
        exact le_trans hSumLe hShiftedDropBound
      have hTailBound :
          Finset.sum (Finset.range (N + 1 - K)) (fun j ↦ cosineSq (j + K)) ≤
            B / (A * δ ^ (2 : ℕ)) := by
        exact (le_div_iff₀ hScalePos).2 (by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hScaledTailBound)
      dsimp [C]
      rw [hSplitCos]
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hTailBound (Finset.sum (Finset.range K) cosineSq)
  have hTailCosine :
      Tendsto (fun N : ℕ ↦ Finset.sum (Finset.range (N + 1)) cosineSq) atTop atTop := by
    simpa [cosineSq] using method.tailReducedDirectionCosineSqPartialSumsDiverge hCosine
  rw [Filter.tendsto_atTop_atTop] at hTailCosine
  obtain ⟨N, hLarge⟩ := hTailCosine (C + 1)
  have hUpper : Finset.sum (Finset.range (N + 1)) cosineSq ≤ C := hPartialBound N
  have hLower : C + 1 ≤ Finset.sum (Finset.range (N + 1)) cosineSq := hLarge N le_rfl
  linarith

/-- Helper for Chapter11 Theorem 11.2.2: removing the harmless one-step shift does not change
the `liminf = 0` conclusion for the source stationarity residual norms. -/
lemma liminf_sourceResidual_eq_zero_of_not_objective_tendsto_atBot
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hUpperModel : method.hasComparisonStepUpperBound)
    (hActive : ∀ k, 1 ≤ k → method.active k)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    liminf (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 := by
  have hTail :=
    method.liminf_sourceResidual_tail_eq_zero_of_not_objective_tendsto_atBot
      hC2f hC2c hFeasibleSet hBoundedInverse hUpperModel hActive hCosine
      hObjective
  -- Remove the same harmless one-step shift used in the Step 2 tail lemma.
  simpa using (Filter.liminf_nat_add
    (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt k‖) 1).symm.trans hTail

/-- Helper for Chapter11 Theorem 11.2.2: a positive trial step on an active reduced ray satisfies
the textbook quadratic upper model once the reduced objective is `C²` on `Set.univ` with a
uniform Hessian bound. -/
lemma reducedObjectiveUpperModel_atActiveStage_of_pos
    (method : Method)
    {M : ℝ}
    (hC2 : ContDiffOn ℝ 2 method.reducedObjective Set.univ)
    (hM : 0 < M)
    (hHessianBound :
      ∀ z : NonbasicPoint, ‖fderiv ℝ (gradient method.reducedObjective) z‖ ≤ M)
    {i : ℕ} (hk : 1 ≤ i + 1) (hactive : method.active (i + 2))
    {β : ℝ} (hβ : 0 < β) :
    method.reducedObjective
        ((method.iterate (i + 1)).2 + β • method.direction (i + 1)) ≤
      method.reducedObjective ((method.iterate (i + 1)).2) +
        β * inner ℝ (method.direction (i + 1)) (method.reducedGradient (i + 1)) +
        (M / 2) * ‖β • method.direction (i + 1)‖ ^ (2 : ℕ) := by
  let xN := (method.iterate (i + 1)).2
  let dBar := method.direction (i + 1)
  have hBaseActive : method.active (i + 1) :=
    ((method.active_succ_iff_not_terminatedAt hk).1 hactive).1
  have hUpper :=
    lineSearchObjective_le_base_add_linear_add_quadratic_onIcc
      method.reducedObjective
      xN
      dBar
      β
      M
      β
      hM
      isOpen_univ
      hβ
      ⟨hβ.le, le_rfl⟩
      (by
        intro z hz
        simp)
      hC2
      (by
        intro z hz
        simpa using hHessianBound z)
  -- Rewrite the Chapter 2 ray model into the owner-side reduced-gradient normal form.
  simpa [xN, dBar, LineSearch.profile_apply, LineSearch.profile_zero, real_inner_comm,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.le, pow_two, mul_assoc, mul_left_comm,
    mul_comm, method.reducedGradient_eq_of_active hk hBaseActive] using hUpper

/-- Helper for Chapter11 Theorem 11.2.2: the explicit reduced-objective `C²` and Hessian-bound
hypotheses package into the owner-side uniform quadratic upper model consumed by the rest of the
proof. -/
lemma hasUniformReducedObjectiveQuadraticUpperModel_of_hessianBound
    (method : Method)
    (hC2 : ContDiffOn ℝ 2 method.reducedObjective Set.univ)
    (hHessianBound :
      ∃ M ∈ Set.Ioi (0 : ℝ),
        ∀ z : NonbasicPoint, ‖fderiv ℝ (gradient method.reducedObjective) z‖ ≤ M) :
    method.hasUniformReducedObjectiveQuadraticUpperModel := by
  rcases hHessianBound with ⟨M, hM, hBound⟩
  refine ⟨M, hM, ?_⟩
  intro i hk hactive β hβ
  rcases lt_or_eq_of_le hβ with hβpos | rfl
  · -- Use the positive-step Chapter 2 upper model at the current active reduced stage.
    exact method.reducedObjectiveUpperModel_atActiveStage_of_pos hC2 hM hBound hk hactive hβpos
  · -- The zero-step case is the base-value inequality.
    simp

/-- Helper for Chapter11 Theorem 11.2.2: in the non-`atBot` branch, the explicit
reduced-objective regularity hypotheses are enough to invoke the already-proved
source-residual convergence theorem. -/
lemma liminf_sourceResidual_eq_zero_of_not_objective_tendsto_atBot_of_exactBoundHypotheses
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hReducedObjectiveC2 : ContDiffOn ℝ 2 method.reducedObjective Set.univ)
    (hReducedObjectiveHessianBound :
      ∃ M ∈ Set.Ioi (0 : ℝ),
        ∀ z : NonbasicPoint, ‖fderiv ℝ (gradient method.reducedObjective) z‖ ≤ M)
    (hRun : method.InfiniteGeneratedRun)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge)
    (hObjective :
      ¬ Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot) :
    liminf (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 := by
  have hUpperModel :
      method.hasUniformReducedObjectiveQuadraticUpperModel :=
    method.hasUniformReducedObjectiveQuadraticUpperModel_of_hessianBound
      hReducedObjectiveC2 hReducedObjectiveHessianBound
  -- Route correction: the current owner records reduced-objective regularity explicitly, so we
  -- first package it into the owner-side upper-model hypothesis before reusing the proven branch.
  exact method.liminf_sourceResidual_eq_zero_of_not_objective_tendsto_atBot
    hC2f
    hC2c
    hFeasibleSet
    hBoundedInverse
    (method.hasComparisonStepUpperBound_of_uniform hUpperModel)
    (fun k hk ↦ hRun.active hk)
    hCosine
    hObjective

/-- Chapter11 Theorem 11.2.2. Theorem 11.2.2 assumes
that the objective `f(x)` and the constraint map `c(x)` are twice continuously differentiable,
and that the feasible set `X` used by the elimination method contains every equality-feasible
point `x` with `constraint x = 0`. If the inverse of
`((∇ c(x)ᵀ)ᵀ) * ∇ c(x)ᵀ` is uniformly bounded on `X`, then Algorithm 11.2.1 with exact line
searches, together with the explicit reduced-objective regularity hypotheses that make the
source proof's implicit elimination estimate available in the current owner, along an infinite
generated run, and the divergence condition `(11.2.24)` ensure that either the source
stationarity residual
`∇ f(x_k) - ∇ c(x_k)ᵀ λ_k`, with `λ_k = [∇ c(x_k)ᵀ]^+ ∇ f(x_k)` represented here by
`method.sourceMultiplierAt k`, has `liminf` norm equal to `0`, or the objective values satisfy
`f(x_k) → -∞`. -/
theorem liminf_stationarityResidualNorm_eq_zero_or_objective_tendsto_atBot
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet :
      ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hReducedObjectiveC2 : ContDiffOn ℝ 2 method.reducedObjective Set.univ)
    (hReducedObjectiveHessianBound :
      ∃ M ∈ Set.Ioi (0 : ℝ),
        ∀ z : NonbasicPoint, ‖fderiv ℝ (gradient method.reducedObjective) z‖ ≤ M)
    (hRun : method.InfiniteGeneratedRun)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge) :
    liminf (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 ∨
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot := by
  by_cases hObjective :
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot
  · -- The divergent-objective branch is one side of the source dichotomy.
    exact Or.inr hObjective
  · -- Otherwise, reuse the already-proved non-`atBot` branch after packaging the explicit
    -- reduced-objective regularity into the owner-side upper-model hypothesis.
    exact Or.inl <|
      method.liminf_sourceResidual_eq_zero_of_not_objective_tendsto_atBot_of_exactBoundHypotheses
        hC2f
        hC2c
        hFeasibleSet
        hBoundedInverse
        hReducedObjectiveC2
        hReducedObjectiveHessianBound
        hRun
        hCosine
        hObjective

#print axioms VariableEliminationMethod.basicConstraintJacobianTransposeAt
#print axioms VariableEliminationMethod.nonbasicConstraintJacobianTransposeAt
#print axioms VariableEliminationMethod.constraintGramAt
#print axioms VariableEliminationMethod.sourceMultiplierAt
#print axioms VariableEliminationMethod.stationarityResidualAt
#print axioms VariableEliminationMethod.sourceStationarityResidualAt
#print axioms variableEliminationUpdate
#print axioms variableEliminationReducedFeasibleSet
#print axioms variableEliminationReducedObjective
#print axioms variableEliminationLineSearchDomain

/-- Theorem 11.2.2 for bounded nonbasic iterates and a smooth elimination
graph. The reduced objective inherits its differentiability by composition.
The second alternative from the textbook is excluded by compactness. -/
theorem liminf_stationarityResidualNorm_eq_zero_of_bounded_reduced_iterates
    (method : Method)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hFeasibleSet : ∀ x : Point, method.constraint x = 0 → x ∈ method.feasibleSet)
    (hBoundedInverse : method.uniformlyBoundedConstraintGramInverse)
    (hGraph : ContDiff ℝ 2 method.graphPoint)
    (hb : Bornology.IsBounded (Set.range fun k => (method.iterate k).2))
    (hRun : method.InfiniteGeneratedRun)
    (hCosine : method.reducedDirectionCosineSqPartialSumsDiverge) :
    liminf (fun k : ℕ ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 := by
  have hf : ContDiff ℝ 2 method.reducedObjective := hC2f.comp hGraph
  refine method.liminf_sourceResidual_eq_zero_of_not_objective_tendsto_atBot
    hC2f hC2c hFeasibleSet hBoundedInverse
    (method.hasComparisonStepUpperBound_of_bounded hf hb)
    (fun _ hk => hRun.active hk) hCosine ?_
  obtain ⟨b, hlo⟩ := (hb.isCompact_closure.image hf.continuous).bddBelow
  intro hbot
  obtain ⟨k, hk, hlt⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (hbot.eventually (eventually_lt_atBot b))).exists
  have hle : b ≤ method.reducedObjective (method.iterate k).2 :=
    hlo ⟨_, subset_closure ⟨k, rfl⟩, rfl⟩
  have hEq : method.objective (method.iterate k) = method.reducedObjective (method.iterate k).2 :=
    congrArg method.objective (method.iterate_eq_graphPoint_of_active hk (hRun.active hk))
  exact hlt.not_ge (hEq.symm ▸ hle)

namespace Escape

theorem condition_11224 : run.reducedDirectionCosineSqPartialSumsDiverge := by
  have hl (n : ℕ) : (X (n+1) - X 1) / 1440 ≤
      ∑ k ∈ Finset.Icc 1 n, run.reducedDirectionCosine k ^ 2 := by
    have hi : Finset.Ico 1 (n+1) = Finset.Icc 1 n := Finset.Ico_succ_right_eq_Icc _ _
    rw [← hi, ← Finset.sum_Ico_sub X (Nat.succ_le_succ (Nat.zero_le n)), Finset.sum_div]
    exact Finset.sum_le_sum fun k _ => angle k
  apply tendsto_atTop_mono hl
  refine tendsto_atTop.2 fun y => ?_
  filter_upwards [X_tendsto.eventually (eventually_ge_atTop (1440*y + X 1))] with k hk
  change 1440*y + X 1 ≤ X k at hk
  rw [X]
  linarith [step_pos k]

theorem not_atBot :
    ¬ Tendsto (fun k => run.objective (run.iterate k)) atTop atBot := by
  intro h
  obtain ⟨k, hk⟩ := (h.eventually (eventually_lt_atBot 0)).exists
  exact (F_pos (p k)).not_ge hk.le

lemma smooth_objective : ContDiff ℝ 2 run.objective := smooth.comp contDiff_snd

lemma smooth_graph : ContDiff ℝ 2 run.graphPoint :=
  (contDiff_const (c := (0 : B))).prodMk contDiff_id

/-- Even a uniform quadratic upper bound at just the comparison steps fails. -/
theorem no_comparison_bound : ¬ run.hasComparisonStepUpperBound := by
  intro hu
  have h := run.liminf_sourceResidual_eq_zero_of_not_objective_tendsto_atBot
    smooth_objective contDiff_fst (fun _ hx => hx) inverse_bounded hu
    (fun _ _ => trivial) condition_11224 not_atBot
  exact (by norm_num : ¬ (2 : ℝ) ≤ 0) (h ▸ lower)

end Escape

/-- Counterexample to the dichotomy of Theorem 11.2.2 as printed.
Even with a linear constraint, a smooth global elimination graph and a positive
objective, exact minimization and (11.2.24) alone do not suffice. -/
theorem counterexample_to_unqualified_dichotomy :
    ∃ method : @VariableEliminationMethod 1 2,
      ContDiff ℝ 2 method.objective ∧ ContDiff ℝ 2 method.constraint ∧
      (∀ x, method.constraint x = 0 ↔ x ∈ method.feasibleSet) ∧
      method.uniformlyBoundedConstraintGramInverse ∧
      ContDiff ℝ 2 method.graphPoint ∧ ContDiff ℝ 2 method.reducedObjective ∧
      method.InfiniteGeneratedRun ∧ method.reducedDirectionCosineSqPartialSumsDiverge ∧
      (∀ z, 0 < method.objective z) ∧
      2 ≤ liminf (fun k ↦ ‖method.sourceStationarityResidualAt k‖) atTop ∧
      ¬ (liminf (fun k ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 ∨
          Tendsto (fun k ↦ method.objective (method.iterate k)) atTop atBot) := by
  refine ⟨Escape.run, Escape.smooth_objective, contDiff_fst, fun _ => Iff.rfl,
    Escape.inverse_bounded, Escape.smooth_graph, Escape.smooth, ⟨rfl, fun _ _ => trivial⟩,
    Escape.condition_11224, fun x => Escape.F_pos x.2, Escape.lower, ?_⟩
  rintro (h | h)
  · exact (by norm_num : ¬ (2 : ℝ) ≤ 0) (h ▸ Escape.lower)
  · exact Escape.not_atBot h

namespace Escape.Steep

variable {A : Search}

lemma cos_one (hs : Steep A) (k : ℕ) : A.run.reducedDirectionCosine k = 1 := by
  change -inner ℝ (A.dir k) (A.grad k) / (‖A.dir k‖ * ‖A.grad k‖) = 1
  rw [hs.negative, inner_neg_left, neg_neg, norm_neg, real_inner_self_eq_norm_sq, hs.norm]
  norm_num

lemma divergent (hs : Steep A) : A.run.reducedDirectionCosineSqPartialSumsDiverge := by
  unfold reducedDirectionCosineSqPartialSumsDiverge
  simp_rw [hs.cos_one, one_pow]
  simpa [Nat.card_Icc] using (tendsto_natCast_atTop_atTop (R := ℝ))

end Escape.Steep

/-- The counterexample persists with the specific choice following (11.2.26):
the negative reduced gradient at every stage. The exact step is unique
even on the full line and the reduced problem has a unique minimizer. -/
theorem counterexample_steepest_descent :
    ∃ method : @VariableEliminationMethod 1 2,
      ContDiff ℝ 2 method.objective ∧ ContDiff ℝ 2 method.constraint ∧
      (∀ x, method.constraint x = 0 ↔ x ∈ method.feasibleSet) ∧
      method.uniformlyBoundedConstraintGramInverse ∧
      ContDiff ℝ 2 method.graphPoint ∧
      (∀ r : WithTop ℕ∞, ContDiff ℝ r method.reducedObjective) ∧
      (∃ z, method.reducedObjective z = 0 ∧ ∀ y, y ≠ z → 0 < method.reducedObjective y) ∧
      method.InfiniteGeneratedRun ∧ method.reducedDirectionCosineSqPartialSumsDiverge ∧
      Tendsto (fun k => ‖(method.iterate k).2‖) atTop atTop ∧
      (∀ k, method.direction k = -method.reducedGradient k ∧
        method.stepSize k = 1/2 ∧ method.reducedDirectionCosine k = 1 ∧
        ‖method.sourceStationarityResidualAt k‖ = 2 ∧ 9/4 < method.objective (method.iterate k) ∧
        ∀ t : ℝ, t ≠ method.stepSize k →
          method.objective (method.iterate (k+1)) <
            method.reducedObjective ((method.iterate k).2 + t • method.direction k)) ∧
      ¬ (liminf (fun k ↦ ‖method.sourceStationarityResidualAt k‖) atTop = 0 ∨
          Tendsto (fun k ↦ method.objective (method.iterate k)) atTop atBot) := by
  obtain ⟨A,h⟩ := Escape.steep_exists
  refine ⟨A.run, (h.smooth 2).comp contDiff_snd, contDiff_fst, fun _ => Iff.rfl,
    A.inverse_bounded, (contDiff_const (c := (0 : Escape.B))).prodMk contDiff_id,
    h.smooth, h.best, ⟨rfl, fun _ _ => trivial⟩, h.divergent, h.unbounded,
    fun k => ⟨h.negative k, h.step k, h.cos_one k, h.residual_norm k, h.gap k, h.strict k⟩, ?_⟩
  rintro (he | he)
  · rw [h.lower_limit] at he
    norm_num at he
  · exact h.not_bot he

end VariableEliminationMethod

end Chapter11Theorem1122
