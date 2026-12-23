/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_3

noncomputable section

open Filter Metric
open scoped BigOperators

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace SubgradientMethod

/-- The source stepsize conditions `(14.3.14)` and `(14.3.15)` for Algorithm 14.3.1:
the positive stepsizes recorded by `method.stepSize` tend to `0` and remain nonsummable.
The positivity itself is already part of the chapter owner `SubgradientMethod`. -/
def HasVanishingNonsummableStepSizes (method : SubgradientMethod E) : Prop :=
  Tendsto (fun k : ℕ ↦ method.stepSize (k + 1)) atTop (nhds 0) ∧
    ¬ Summable (fun k : ℕ ↦ method.stepSize (k + 1))

/-- Unfolding `method.HasVanishingNonsummableStepSizes` gives the vanishing and nonsummability
conditions on the shifted stepsize sequence from `(14.3.14)` and `(14.3.15)`. -/
theorem hasVanishingNonsummableStepSizes_iff
    (method : SubgradientMethod E) :
    method.HasVanishingNonsummableStepSizes ↔
      Tendsto (fun k : ℕ ↦ method.stepSize (k + 1)) atTop (nhds 0) ∧
        ¬ Summable (fun k : ℕ ↦ method.stepSize (k + 1)) :=
  Iff.rfl

end SubgradientMethod

/-- Helper for Chapter14 Theorem 14.3.4: if a nonnegative tail is controlled by a telescoping
difference of a sequence bounded below, then that tail is summable. -/
private lemma summable_nat_add_of_nonneg_of_tail_le_telescope_of_bddBelow
    {u a : ℕ → ℝ}
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (hLower : BddBelow (Set.range u))
    {N : ℕ}
    (hDrop : ∀ j ≥ N, a j ≤ u j - u (j + 1)) :
    Summable (fun n : ℕ ↦ a (N + n)) := by
  let s : ℕ → ℝ := fun n ↦ Finset.sum (Finset.range n) (fun i ↦ a (N + i))
  have hs_mono : Monotone s := by
    refine monotone_nat_of_le_succ ?_
    intro n
    dsimp [s]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (ha_nonneg _)
  have hTelescoping :
      ∀ n : ℕ, s n ≤ u N - u (N + n) := by
    intro n
    induction n with
    | zero =>
        simp [s]
    | succ n ih =>
        have hStep : a (N + n) ≤ u (N + n) - u (N + n + 1) :=
          hDrop (N + n) (Nat.le_add_right N n)
        have hStep' : a (N + n) ≤ u (N + n) - u (N + (n + 1)) := by
          simpa [Nat.add_assoc] using hStep
        have hsum :
            s (n + 1) ≤ u N - u (N + (n + 1)) := by
          rw [show s (n + 1) = s n + a (N + n) by
            simpa [s] using (Finset.sum_range_succ (f := fun i ↦ a (N + i)) n)]
          linarith
        simpa [Nat.add_assoc] using hsum
  rcases hLower with ⟨L, hL⟩
  have hs_bddAbove : BddAbove (Set.range s) := by
    refine ⟨u N - L, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hLowerTail : L ≤ u (N + n) := hL ⟨N + n, rfl⟩
    linarith [hTelescoping n]
  have hs_tendsto :
      Tendsto s atTop (nhds (⨆ n, s n)) :=
    tendsto_atTop_ciSup hs_mono hs_bddAbove
  exact ((hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ ha_nonneg (N + n)) (⨆ n, s n)).2 <| by
      simpa [s]).summable

-- The main theorem is proved below after three theorem-local bridge lemmas:
-- a frequent-sublevel lemma, a compact shell-gap lemma, and a one-step `infDist` monotonicity
-- lemma for sufficiently bad objective values.
/-- Helper for Chapter14 Theorem 14.3.4: every fixed positive objective sublevel above
`f⋆[method.objective]` is visited frequently when the stepsizes vanish but remain nonsummable. -/
lemma frequently_objective_le_optimalValue_add_of_vanishingNonsummableSteps
    (method : SubgradientMethod E)
    [FiniteDimensional ℝ E]
    (h_convex : ConvexOn ℝ Set.univ method.objective)
    (h_solution : Set.Nonempty S⋆[method.objective])
    (h_steps : method.HasVanishingNonsummableStepSizes)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ k : ℕ in atTop, method.objective (method (k + 1)) ≤ f⋆[method.objective] + δ := by
  rcases h_solution with ⟨xStar, hxStar⟩
  rcases exists_sublevelBall_le_optimalValue_add_halfDelta
      method.objective h_convex hxStar hδ with
    ⟨ρ, hρ, hball⟩
  rcases h_steps with ⟨h_vanish, h_notSummable⟩
  by_contra hNotFreq
  have hEventuallyBad :
      ∀ᶠ k : ℕ in atTop, f⋆[method.objective] + δ < method.objective (method (k + 1)) := by
    by_contra hNotEventually
    exact hNotFreq (by simpa [Filter.Frequently, not_le] using hNotEventually)
  rw [Filter.eventually_atTop] at hEventuallyBad
  rcases hEventuallyBad with ⟨Nbad, hBadTail⟩
  rw [Metric.tendsto_atTop] at h_vanish
  rcases h_vanish ρ hρ with ⟨Nsmall, hSmallTail⟩
  let N : ℕ := max Nbad Nsmall
  let u : ℕ → ℝ := fun k ↦ ‖method (k + 1) - xStar‖ ^ 2
  have hLower : BddBelow (Set.range u) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact sq_nonneg _⟩
  have hDrop :
      ∀ j ≥ N, ρ * method.stepSize (j + 1) ≤ u j - u (j + 1) := by
    intro j hj
    have hjBad : f⋆[method.objective] + δ < method.objective (method (j + 1)) :=
      hBadTail j (le_trans (le_max_left _ _) hj)
    have hjSubgrad :
        method.subgradient (j + 1) ∈ subdifferentialAt method.objective (method (j + 1)) :=
      method.subgradient_mem_at (show 1 ≤ j + 1 by simp)
    have hjα_pos : 0 < method.stepSize (j + 1) :=
      method.stepSize_pos (j + 1) (show 1 ≤ j + 1 by simp)
    have hjα_lt_ρ : method.stepSize (j + 1) < ρ := by
      have hj_nonneg : 0 ≤ method.stepSize (j + 1) := hjα_pos.le
      simpa [Real.dist_eq, abs_of_nonneg hj_nonneg] using
        hSmallTail j (le_trans (le_max_right _ _) hj)
    have hjα_lt : method.stepSize (j + 1) < 2 * ρ := by
      linarith
    have hIterate :
        method (j + 2) =
          method (j + 1) +
            method.stepSize (j + 1) •
              normalizedSubgradientDirection (method.subgradient (j + 1)) := by
      simpa [SubgradientMethod.directionAt_eq] using
        method.iterate_succ_eq_add_direction (k := j + 1) (show 1 ≤ j + 1 by simp)
    have hStepSq :
        ‖method (j + 2) - xStar‖ ^ 2 <
          ‖method (j + 1) - xStar‖ ^ 2 -
            method.stepSize (j + 1) * (2 * ρ - method.stepSize (j + 1)) := by
      simpa [hIterate] using
        norm_sq_subgradient_step_lt_sub_of_badBall
          method.objective
          hxStar
          hρ
          hδ
          hball
          hjBad
          hjSubgrad
          hjα_pos
          hjα_lt
    have hFactor :
        ρ * method.stepSize (j + 1) ≤
          method.stepSize (j + 1) * (2 * ρ - method.stepSize (j + 1)) := by
      nlinarith [hjα_pos, hjα_lt_ρ]
    dsimp [u]
    nlinarith [hStepSq, hFactor]
  have hScaledSummable :
      Summable (fun n : ℕ ↦ ρ * method.stepSize (N + n + 1)) := by
    have ha_nonneg : ∀ j : ℕ, 0 ≤ ρ * method.stepSize (j + 1) := by
      intro j
      exact mul_nonneg hρ.le (method.stepSize_pos (j + 1) (show 1 ≤ j + 1 by simp)).le
    simpa [Nat.add_assoc] using
      summable_nat_add_of_nonneg_of_tail_le_telescope_of_bddBelow
        (u := u)
        (a := fun j : ℕ ↦ ρ * method.stepSize (j + 1))
        ha_nonneg
        hLower
        hDrop
  have hTailSummable :
      Summable (fun n : ℕ ↦ method.stepSize (N + n + 1)) := by
    simpa [Nat.add_assoc] using
      (summable_mul_left_iff (show ρ ≠ 0 by exact ne_of_gt hρ)).1 hScaledSummable
  have hShiftSummable :
      Summable (fun k : ℕ ↦ method.stepSize (k + 1)) := by
    exact (summable_nat_add_iff N).1 (by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hTailSummable)
  exact h_notSummable hShiftSummable

/-- Helper for Chapter14 Theorem 14.3.4: bounded optimal solution sets give a uniform positive
objective gap on every positive-distance shell around `S⋆[method.objective]`. -/
lemma exists_pos_objectiveGap_of_le_infDist
    (method : SubgradientMethod E)
    [FiniteDimensional ℝ E]
    (h_convex : ConvexOn ℝ Set.univ method.objective)
    (h_solution : Set.Nonempty S⋆[method.objective])
    (h_bounded : Bornology.IsBounded S⋆[method.objective])
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : E, ε ≤ infDist z S⋆[method.objective] →
        f⋆[method.objective] + c ≤ method.objective z := by
  let shell : Set E := {z : E | infDist z S⋆[method.objective] = ε}
  rcases h_solution with ⟨xStar, hxStar⟩
  let _ : ProperSpace E := FiniteDimensional.proper_real E
  have hObjectiveCont : Continuous method.objective := by
    -- Finite-dimensional convex functions are continuous at every point of the ambient space.
    refine continuous_iff_continuousAt.2 ?_
    intro z
    exact (continuousWithinAt_univ method.objective z).1
      (h_convex.continuousOn isOpen_univ z (by simp))
  have hOptimalValueLower :
      ∀ z : E, f⋆[method.objective] ≤ method.objective z := by
    intro z
    exact optimalValue_le_of_nonempty_solution method.objective ⟨xStar, hxStar⟩ z
  have hSolutionClosed : IsClosed S⋆[method.objective] := by
    -- The minimizer set is the closed level set `{z | method.objective z = f⋆[method.objective]}`.
    have hEq :
        S⋆[method.objective] = {z : E | method.objective z = f⋆[method.objective]} := by
      ext z
      constructor
      · intro hz
        exact optimalValue_eq_of_mem_optimalSolutionSet method.objective hz
      · intro hz
        rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
        intro y
        calc
          method.objective z = f⋆[method.objective] := hz
          _ ≤ method.objective y := hOptimalValueLower y
    rw [hEq]
    exact isClosed_eq hObjectiveCont continuous_const
  have hShellCompact : IsCompact shell := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · -- The shell is the closed level set of the continuous distance function.
      simpa [shell] using
        isClosed_eq (Metric.continuous_infDist_pt (S⋆[method.objective])) continuous_const
    · rcases h_bounded.subset_closedBall xStar with ⟨R, hR⟩
      refine (Bornology.IsBounded.subset
        (Metric.isBounded_closedBall (x := xStar) (r := R + ε))) ?_
      intro z hz
      rcases hSolutionClosed.exists_infDist_eq_dist ⟨xStar, hxStar⟩ z with ⟨y, hy, hyDist⟩
      have hyBall : dist y xStar ≤ R := by
        simpa [Metric.mem_closedBall] using hR hy
      have hyDist' : dist z y = ε := by
        simpa [shell] using hyDist.symm.trans hz
      have hzBall : dist z xStar ≤ R + ε := by
        calc
          dist z xStar ≤ dist z y + dist y xStar := dist_triangle _ _ _
          _ = ε + dist y xStar := by rw [hyDist']
          _ ≤ R + ε := by linarith
      simpa [Metric.mem_closedBall, add_comm] using hzBall
  have hShellStrict :
      ∀ z ∈ shell, f⋆[method.objective] < method.objective z := by
    intro z hz
    by_contra hzNot
    have hzMem : z ∈ S⋆[method.objective] := by
      rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
      intro y
      have hyLower := hOptimalValueLower y
      have hzUpper : method.objective z ≤ f⋆[method.objective] := le_of_not_gt hzNot
      linarith
    have : infDist z S⋆[method.objective] = 0 := infDist_zero_of_mem hzMem
    have hzShell : infDist z S⋆[method.objective] = ε := hz
    linarith
  obtain ⟨m, hmStrict, hmLower⟩ :=
    hShellCompact.exists_forall_le' hObjectiveCont.continuousOn hShellStrict
  refine ⟨m - f⋆[method.objective], by linarith, ?_⟩
  intro z hzFar
  let g : ℝ → ℝ := fun t ↦
    infDist (((1 - t) : ℝ) • xStar + t • z) S⋆[method.objective]
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    -- The distance-to-solution-set map is continuous, and the segment map is continuous in `t`.
    have hSegmentCont :
        Continuous fun t : ℝ ↦ ((1 - t) : ℝ) • xStar + t • z := by
      continuity
    exact ((Metric.continuous_infDist_pt _).comp hSegmentCont).continuousOn
  have hg0 : g 0 = 0 := by
    simpa [g] using
      (infDist_zero_of_mem hxStar :
        infDist xStar S⋆[method.objective] = 0)
  have hg1 : ε ∈ Set.Icc (g 0) (g 1) := by
    constructor
    · simpa [hg0] using hε.le
    · simpa [g] using hzFar
  rcases intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hgCont hg1 with
    ⟨t, ht, htEq⟩
  let y : E := ((1 - t) : ℝ) • xStar + t • z
  have hyShell : y ∈ shell := by
    simpa [shell, g, y] using htEq
  have hyLower :
      m ≤ method.objective y :=
    hmLower y hyShell
  have hyConvex :
      method.objective y ≤
        (1 - t) * method.objective xStar + t * method.objective z := by
    -- Convexity controls the objective along the segment from `xStar` to `z`.
    simpa [y] using
      h_convex.2 (by simp : xStar ∈ Set.univ) (by simp : z ∈ Set.univ)
        (sub_nonneg.mpr ht.2) ht.1 (by linarith [ht.1, ht.2])
  have hxStarEq :
      method.objective xStar = f⋆[method.objective] :=
    optimalValue_eq_of_mem_optimalSolutionSet method.objective hxStar
  have hzGapNonneg :
      0 ≤ method.objective z - f⋆[method.objective] := by
    linarith [hOptimalValueLower z]
  have hControl :
      m - f⋆[method.objective] ≤
        t * (method.objective z - f⋆[method.objective]) := by
    rw [hxStarEq] at hyConvex
    linarith
  have hControl' :
      m - f⋆[method.objective] ≤ method.objective z - f⋆[method.objective] := by
    have htMul :
        t * (method.objective z - f⋆[method.objective]) ≤
          method.objective z - f⋆[method.objective] := by
      nlinarith [hzGapNonneg, ht.1, ht.2]
    exact le_trans hControl htMul
  linarith

/-- Helper for Chapter14 Theorem 14.3.4: bounded optimal solution sets yield a positive
`infDist`-neighborhood on which the objective stays below `f⋆[method.objective] + δ / 2`. -/
lemma exists_pos_sublevelNeighborhood_of_bounded_optimalSolutionSet
    (method : SubgradientMethod E)
    [FiniteDimensional ℝ E]
    (h_convex : ConvexOn ℝ Set.univ method.objective)
    (h_solution : Set.Nonempty S⋆[method.objective])
    (h_bounded : Bornology.IsBounded S⋆[method.objective])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z : E, infDist z S⋆[method.objective] ≤ ρ →
        method.objective z ≤ f⋆[method.objective] + δ / 2 := by
  rcases h_solution with ⟨xStar, hxStar⟩
  let _ : ProperSpace E := FiniteDimensional.proper_real E
  have hObjectiveCont : Continuous method.objective := by
    -- Finite-dimensional convex functions are continuous on the ambient space.
    refine continuous_iff_continuousAt.2 ?_
    intro z
    exact (continuousWithinAt_univ method.objective z).1
      (h_convex.continuousOn isOpen_univ z (by simp))
  have hOptimalValueLower :
      ∀ z : E, f⋆[method.objective] ≤ method.objective z := by
    intro z
    exact optimalValue_le_of_nonempty_solution method.objective ⟨xStar, hxStar⟩ z
  have hSolutionClosed : IsClosed S⋆[method.objective] := by
    have hEq :
        S⋆[method.objective] = {z : E | method.objective z = f⋆[method.objective]} := by
      ext z
      constructor
      · intro hz
        exact optimalValue_eq_of_mem_optimalSolutionSet method.objective hz
      · intro hz
        rw [mem_optimalSolutionSet_iff, isMinOn_univ_iff]
        intro y
        calc
          method.objective z = f⋆[method.objective] := hz
          _ ≤ method.objective y := hOptimalValueLower y
    rw [hEq]
    exact isClosed_eq hObjectiveCont continuous_const
  have hSolutionCompact : IsCompact S⋆[method.objective] := by
    exact Metric.isCompact_of_isClosed_isBounded hSolutionClosed h_bounded
  let badSet : Set E := {z : E | f⋆[method.objective] + δ / 2 ≤ method.objective z}
  have hBadClosed : IsClosed badSet := by
    simpa [badSet] using isClosed_le continuous_const hObjectiveCont
  have hDisjoint : Disjoint S⋆[method.objective] badSet := by
    refine Set.disjoint_left.2 ?_
    intro z hzSol hzBad
    have hzEq :
        method.objective z = f⋆[method.objective] :=
      optimalValue_eq_of_mem_optimalSolutionSet method.objective hzSol
    have hzBad' : f⋆[method.objective] + δ / 2 ≤ method.objective z := by
      simpa [badSet] using hzBad
    linarith
  obtain ⟨r, hr, hsep⟩ :=
    exists_pos_forall_lt_edist hSolutionCompact hBadClosed hDisjoint
  refine ⟨r / 2, by positivity, ?_⟩
  intro z hz
  by_cases hzBad : z ∈ badSet
  · exfalso
    have hrReal : 0 < (r : ℝ) := NNReal.coe_pos.2 hr
    have hzInfLt : infDist z S⋆[method.objective] < (r : ℝ) := by
      linarith
    rcases (Metric.infDist_lt_iff ⟨xStar, hxStar⟩).1 hzInfLt with ⟨y, hy, hyDist⟩
    have hsepENN : (r : ENNReal) < edist y z := hsep y hy z hzBad
    have hsepNN : r < nndist y z := by
      rw [edist_nndist] at hsepENN
      exact ENNReal.coe_lt_coe.mp hsepENN
    have hsepReal : (r : ℝ) < dist y z := by
      exact_mod_cast hsepNN
    have hyDist' : dist y z < (r : ℝ) := by
      simpa [dist_comm] using hyDist
    linarith
  · exact le_of_lt (lt_of_not_ge (by simpa [badSet] using hzBad))

/-- Helper for Chapter14 Theorem 14.3.4: a sufficiently bad objective value makes the next
distance to the optimal solution set no larger than the current one. -/
lemma infDist_le_of_badObjective
    (f : E → ℝ)
    (h_solution : Set.Nonempty S⋆[f])
    {z : E} {ρ δ α : ℝ} {ξ : StrongDual ℝ E}
    (hρ : 0 < ρ)
    (hδ : 0 < δ)
    (hsublevel : ∀ y : E, infDist y S⋆[f] ≤ ρ → f y ≤ f⋆[f] + δ / 2)
    (hBad : f⋆[f] + δ < f z)
    (hξ : ξ ∈ subdifferentialAt f (z))
    (hα_pos : 0 < α)
    (hα_lt : α < 2 * ρ) :
    infDist (z + α • normalizedSubgradientDirection ξ) (S⋆[f]) ≤
      infDist z (S⋆[f]) := by
  refine le_of_forall_pos_lt_add' ?_
  intro ε hε
  rcases (Metric.infDist_lt_iff h_solution).1 (lt_add_of_pos_right _ hε) with
    ⟨xStar, hxStar, hxStarDist⟩
  have hball :
      ∀ y : E, ‖y - xStar‖ ≤ ρ → f y ≤ f⋆[f] + δ / 2 := by
    intro y hy
    refine hsublevel y ?_
    calc
      infDist y S⋆[f] ≤ dist y xStar := Metric.infDist_le_dist_of_mem hxStar
      _ = ‖y - xStar‖ := by rw [dist_eq_norm]
      _ ≤ ρ := hy
  have hStepSq :
      ‖z + α • normalizedSubgradientDirection ξ - xStar‖ ^ 2 <
        ‖z - xStar‖ ^ 2 - α * (2 * ρ - α) := by
    exact norm_sq_subgradient_step_lt_sub_of_badBall
      f
      hxStar
      hρ
      hδ
      hball
      hBad
      hξ
      hα_pos
      hα_lt
  have hStepLe :
      ‖z + α • normalizedSubgradientDirection ξ - xStar‖ ^ 2 ≤
        ‖z - xStar‖ ^ 2 := by
    nlinarith [hStepSq, hα_pos, hα_lt]
  have hNormLe :
      ‖z + α • normalizedSubgradientDirection ξ - xStar‖ ≤ ‖z - xStar‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hStepLe
  calc
    infDist (z + α • normalizedSubgradientDirection ξ) (S⋆[f])
        ≤ dist (z + α • normalizedSubgradientDirection ξ) xStar :=
          Metric.infDist_le_dist_of_mem hxStar
    _ = ‖z + α • normalizedSubgradientDirection ξ - xStar‖ := by rw [dist_eq_norm]
    _ ≤ ‖z - xStar‖ := hNormLe
    _ = dist z xStar := by rw [dist_eq_norm]
    _ < infDist z (S⋆[f]) + ε := hxStarDist

/-- Chapter14 Theorem 14.3.4: in a finite-dimensional
real inner-product space, let `f` be convex, let `optimalSolutionSet f` be nonempty and bounded,
and let `method` be an Algorithm 14.3.1 execution for `f`. If the stepsizes satisfy `(14.3.14)`
and `(14.3.15)`, encoded by `method.HasVanishingNonsummableStepSizes`, then the distance from the
iterates to the optimal solution set tends to `0`. -/
theorem tendsto_infDist_optimalSolutionSet_zero_of_convexOn
    (method : SubgradientMethod E)
    [FiniteDimensional ℝ E]
    (h_convex : ConvexOn ℝ Set.univ method.objective)
    (h_solution : Set.Nonempty S⋆[method.objective])
    (h_bounded : Bornology.IsBounded S⋆[method.objective])
    (h_steps : method.HasVanishingNonsummableStepSizes) :
    Tendsto
      (fun k : ℕ ↦ infDist (method.iterate (k + 1)) S⋆[method.objective])
      atTop
      (nhds 0) := by
  let d : ℕ → ℝ := fun k ↦ infDist (method.iterate (k + 1)) S⋆[method.objective]
  rcases h_steps with ⟨h_vanish, h_notSummable⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_pos_objectiveGap_of_le_infDist
      method h_convex h_solution h_bounded (ε := ε / 2) (by linarith) with
    ⟨c, hc, hGap⟩
  rcases exists_pos_sublevelNeighborhood_of_bounded_optimalSolutionSet
      method h_convex h_solution h_bounded (δ := c / 2) (by linarith) with
    ⟨ρ, hρ, hNear⟩
  have hFreq :
      ∃ᶠ k : ℕ in atTop,
        method.objective (method (k + 1)) ≤ f⋆[method.objective] + c / 2 :=
    frequently_objective_le_optimalValue_add_of_vanishingNonsummableSteps
      method
      h_convex
      h_solution
      ⟨h_vanish, h_notSummable⟩
      (by linarith)
  rw [Metric.tendsto_atTop] at h_vanish
  rcases h_vanish (min (ε / 2) (2 * ρ)) (by positivity) with ⟨N, hSmallTail⟩
  have hStepSmall :
      ∀ k ≥ N, method.stepSize (k + 1) < min (ε / 2) (2 * ρ) := by
    intro k hk
    have hk_nonneg : 0 ≤ method.stepSize (k + 1) :=
      (method.stepSize_pos (k + 1) (show 1 ≤ k + 1 by simp)).le
    simpa [Real.dist_eq, abs_of_nonneg hk_nonneg] using hSmallTail k hk
  have hStayBelow :
      ∀ k ≥ N, d k < ε → d (k + 1) < ε := by
    intro k hk hkDist
    by_cases hkHalf : d k < ε / 2
    · rcases (Metric.infDist_lt_iff h_solution).1 hkHalf with ⟨y, hy, hyDist⟩
      have hStepHalf :
          method.stepSize (k + 1) < ε / 2 :=
        lt_of_lt_of_le (hStepSmall k hk) (min_le_left _ _)
      have hDirNorm :
          ‖normalizedSubgradientDirection (method.subgradient (k + 1))‖ = 1 :=
        normalizedSubgradientDirection_norm_eq_one_of_norm_pos
          (method.subgradient (k + 1))
          (method.subgradient_norm_pos (k + 1) (show 1 ≤ k + 1 by simp))
      have hIterate :
          method.iterate (k + 2) =
            method.iterate (k + 1) +
              method.stepSize (k + 1) •
                normalizedSubgradientDirection (method.subgradient (k + 1)) := by
        simpa [SubgradientMethod.directionAt_eq] using
          method.iterate_succ_eq_add_direction (k := k + 1) (show 1 ≤ k + 1 by simp)
      have hNextDist :
          dist (method.iterate (k + 2)) y < ε := by
        rw [hIterate]
        calc
          dist
              (method.iterate (k + 1) +
                method.stepSize (k + 1) •
                  normalizedSubgradientDirection (method.subgradient (k + 1)))
              y
              ≤
                dist
                  (method.iterate (k + 1) +
                    method.stepSize (k + 1) •
                      normalizedSubgradientDirection (method.subgradient (k + 1)))
                  (method.iterate (k + 1)) +
                  dist (method.iterate (k + 1)) y := by
                    exact dist_triangle _ _ _
          _ = ‖method.stepSize (k + 1) •
                normalizedSubgradientDirection (method.subgradient (k + 1))‖ +
                dist (method.iterate (k + 1)) y := by
                  congr 1
                  rw [dist_eq_norm]
                  simp
          _ = method.stepSize (k + 1) + dist (method.iterate (k + 1)) y := by
                rw [norm_smul, hDirNorm, mul_one,
                  Real.norm_of_nonneg (method.stepSize_pos (k + 1) (show 1 ≤ k + 1 by simp)).le]
          _ < ε / 2 + ε / 2 := by
                gcongr
          _ = ε := by ring
      calc
        d (k + 1) ≤ dist (method.iterate (k + 2)) y := Metric.infDist_le_dist_of_mem hy
        _ < ε := hNextDist
    · have hkHalfLe : ε / 2 ≤ d k := le_of_not_gt hkHalf
      have hkBad :
          f⋆[method.objective] + c / 2 < method.objective (method.iterate (k + 1)) := by
        have hkGap :
            f⋆[method.objective] + c ≤ method.objective (method.iterate (k + 1)) :=
          hGap (method.iterate (k + 1)) hkHalfLe
        linarith
      have hStepRho :
          method.stepSize (k + 1) < 2 * ρ :=
        lt_of_lt_of_le (hStepSmall k hk) (min_le_right _ _)
      have hkSubgrad :
          method.subgradient (k + 1) ∈
            subdifferentialAt method.objective (method.iterate (k + 1)) :=
        method.subgradient_mem_at (show 1 ≤ k + 1 by simp)
      have hkStepPos : 0 < method.stepSize (k + 1) :=
        method.stepSize_pos (k + 1) (show 1 ≤ k + 1 by simp)
      have hIterate :
          method.iterate (k + 2) =
            method.iterate (k + 1) +
              method.stepSize (k + 1) •
                normalizedSubgradientDirection (method.subgradient (k + 1)) := by
        simpa [SubgradientMethod.directionAt_eq] using
          method.iterate_succ_eq_add_direction (k := k + 1) (show 1 ≤ k + 1 by simp)
      have hMono :
          infDist
              (method.iterate (k + 1) +
                method.stepSize (k + 1) •
                  normalizedSubgradientDirection (method.subgradient (k + 1)))
              S⋆[method.objective]
            ≤ d k :=
        infDist_le_of_badObjective
          method.objective
          h_solution
          hρ
          (by linarith)
          hNear
          hkBad
          hkSubgrad
          hkStepPos
          hStepRho
      calc
        d (k + 1)
            = infDist
                (method.iterate (k + 1) +
                  method.stepSize (k + 1) •
                    normalizedSubgradientDirection (method.subgradient (k + 1)))
                S⋆[method.objective] := by
                    simp [d, hIterate]
        _ ≤ d k := hMono
        _ < ε := hkDist
  have hGoodAfterN :
      ∃ k : ℕ, N ≤ k ∧
        method.objective (method (k + 1)) ≤ f⋆[method.objective] + c / 2 := by
    by_contra hNoGood
    have hEventuallyNoGood :
        ∀ᶠ k : ℕ in atTop,
          ¬ method.objective (method (k + 1)) ≤ f⋆[method.objective] + c / 2 := by
      rw [Filter.eventually_atTop]
      refine ⟨N, ?_⟩
      intro k hk
      by_contra hkGood
      exact hNoGood ⟨k, hk, hkGood⟩
    exact hFreq hEventuallyNoGood
  rcases hGoodAfterN with ⟨k0, hk0N, hk0Good⟩
  have hk0Half : d k0 < ε / 2 := by
    by_contra hk0Not
    have hk0Far : ε / 2 ≤ d k0 := le_of_not_gt hk0Not
    have hk0Gap :
        f⋆[method.objective] + c ≤ method.objective (method.iterate (k0 + 1)) :=
      hGap (method.iterate (k0 + 1)) hk0Far
    linarith
  have hk0Close : d k0 < ε := by
    linarith
  have hTail : ∀ t : ℕ, d (k0 + t) < ε := by
    intro t
    induction t with
    | zero =>
        simpa using hk0Close
    | succ t iht =>
        have hbase : N ≤ k0 + t := le_trans hk0N (Nat.le_add_right k0 t)
        exact hStayBelow (k0 + t) hbase iht
  refine ⟨k0, ?_⟩
  intro m hm
  rcases Nat.exists_eq_add_of_le hm with ⟨t, rfl⟩
  have htail := hTail t
  simpa [d, Real.dist_eq, abs_of_nonneg infDist_nonneg] using htail

#print axioms SubgradientMethod.HasVanishingNonsummableStepSizes
#print axioms tendsto_infDist_optimalSolutionSet_zero_of_convexOn

end
