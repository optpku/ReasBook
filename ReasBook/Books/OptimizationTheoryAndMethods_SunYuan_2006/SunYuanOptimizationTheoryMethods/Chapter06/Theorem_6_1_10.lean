/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Instances.Real.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_3
import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1
import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6.Neighborhood
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_9
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_8

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

-- Local declaration justification (source-local notation): this item is fixed to the concrete
-- Chapter 6 ambient space `ℝ^n = EuclideanSpace ℝ (Fin n)`, and the alias stays local to this
-- source-facing theorem file rather than introducing a reusable owner-level synonym.
local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace TrustRegionAlgorithm

/-- A source-faithful Chapter 6 companion of Assumption `(A₀)` for Theorem `6.1.10`: besides the
base trust-region package, `f` is `C^1` on an open neighborhood containing the closure of the
initial lower level set. This is the exact regularity used by the source argument when
`gradient f` is evaluated at cluster points of bounded strict-tail subsequences. -/
class TrustRegionAssumptionA0GradientConvergence
    (f : Point → ℝ) (x0 : Point) (subproblem : ℕ → TrustRegionSubproblem n)
    (s : ℕ → Point) : Prop extends
      TrustRegionAssumptionA0 f x0 subproblem s where
  exists_closureTrialNeighborhood :
    ∃ trialNeighborhood : Set Point,
      IsOpen trialNeighborhood ∧
        closure (lowerLevelSetOn Set.univ f x0) ⊆ trialNeighborhood ∧
          ContDiffOn ℝ 1 f trialNeighborhood

/-- The closure-neighborhood companion hypotheses for Chapter06 Theorem 6.1.10 are exactly the
owner-level regularity package used by Lemma `6.1.7`. -/
instance toTrustRegionAssumptionA0ClosureTrialNeighborhood
    {f : Point → ℝ} {x0 : Point} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point} [h : TrustRegionAssumptionA0GradientConvergence f x0 subproblem s] :
    TrustRegionAssumptionA0ClosureTrialNeighborhood f x0 subproblem s :=
  { toTrustRegionAssumptionA0 := h.toTrustRegionAssumptionA0
    exists_closureTrialNeighborhood := h.exists_closureTrialNeighborhood }

/-- The Theorem `6.1.10` companion hypotheses imply that the objective is bounded below on the
initial lower level set: boundedness makes the closure compact, and continuity on the closure
neighborhood transports that compactness to the objective image. This recovers the lower-bound
bridge imported from Theorem `6.1.9` without storing it as primitive `6.1.10` data. -/
lemma objectiveLowerBound_of_gradientConvergence
    {f : Point → ℝ} {x0 : Point} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point} [h : TrustRegionAssumptionA0GradientConvergence f x0 subproblem s] :
    BddBelow (f '' lowerLevelSetOn Set.univ f x0) := by
  let hA0 : TrustRegionAssumptionA0 f x0 subproblem s := inferInstance
  rcases h.exists_closureTrialNeighborhood with
    ⟨trialNeighborhood, _, hClosureSubset, hC1⟩
  have hCompactClosure : IsCompact (closure (lowerLevelSetOn Set.univ f x0)) :=
    hA0.levelSet_bounded.isCompact_closure
  have hContOnClosure : ContinuousOn f (closure (lowerLevelSetOn Set.univ f x0)) :=
    hC1.continuousOn.mono hClosureSubset
  have hBddClosure :
      BddBelow (f '' closure (lowerLevelSetOn Set.univ f x0)) :=
    hCompactClosure.bddBelow_image hContOnClosure
  refine hBddClosure.mono ?_
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, subset_closure hx, rfl⟩

/-- The Theorem `6.1.10` companion owner recovers the lower-bound bridge required by the
imported Theorem `6.1.9` package from boundedness of the initial lower level set and continuity
on its closure neighborhood. -/
instance toTrustRegionAssumptionA0SourceFaithful
    {f : Point → ℝ} {x0 : Point} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point} [h : TrustRegionAssumptionA0GradientConvergence f x0 subproblem s] :
    TrustRegionAssumptionA0SourceFaithful f x0 subproblem s :=
  { toTrustRegionAssumptionA0 := inferInstance
    objectiveLowerBound := @objectiveLowerBound_of_gradientConvergence n f x0 subproblem s h }

/-- The Theorem `6.1.10` companion owner recovers the Chapter 6 trial-neighborhood package by
restricting the closure-level neighborhood back to the original lower level set. -/
instance toTrustRegionAssumptionA0TrialNeighborhood
    {f : Point → ℝ} {x0 : Point} {subproblem : ℕ → TrustRegionSubproblem n}
    {s : ℕ → Point} [h : TrustRegionAssumptionA0GradientConvergence f x0 subproblem s] :
    TrustRegionAssumptionA0TrialNeighborhood f x0 subproblem s :=
  { toTrustRegionAssumptionA0 := inferInstance
    exists_trialNeighborhood := by
      rcases h.exists_closureTrialNeighborhood with
        ⟨trialNeighborhood, hOpen, hClosureSubset, hC1⟩
      refine ⟨trialNeighborhood, hOpen, ?_, hC1⟩
      exact fun x hx ↦ hClosureSubset (subset_closure hx) }

/-- Helper for Chapter06 Theorem 6.1.10: on an exact-stop run, any iteration that is not
active-successful keeps the recorded gradient unchanged at the next stage. -/
lemma gradientSuccEq_of_notActiveSuccessful_exactStop
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k)
    {k : ℕ} (hk : ¬ A.activeSuccessfulAt k) :
    A.g (k + 1) = A.g k := by
  by_cases hActive : A.activeAt k
  · have hNotSuccessful : ¬ A.successfulAt k := fun hSuccessful ↦ hk ⟨hActive, hSuccessful⟩
    -- Rejected active steps keep the iterate fixed, so gradient uniqueness identifies the
    -- recorded gradients at consecutive stages.
    have hx : A.x (k + 1) = A.x k := by
      have hReject : ¬ A.η1 ≤ A.r k := by
        simpa [TrustRegionAlgorithm.successfulAt] using hNotSuccessful
      rw [A.iterate_update k hActive]
      simp [hReject]
    have hGradSucc : HasGradientAt f (A.g (k + 1)) (A.x k) := by
      simpa [hx] using A.hasGradientAt (k + 1)
    exact hGradSucc.unique (A.hasGradientAt k)
  · -- Under exact stopping, a non-active iteration is terminated, so the post-stop hypothesis
    -- propagates the recorded gradient.
    have hTerm : A.terminatedAt k := by
      rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.activeAt_iff, hε] at *
      exact le_of_not_gt hActive
    exact hStutter k hTerm

/-- Helper for Chapter06 Theorem 6.1.10: once active-successful iterations disappear, the
recorded gradients agree with the anchor gradient `A.g N` on the remaining tail. -/
lemma gradientEqAnchorOfGradientSuccessFreeTail
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k)
    {N : ℕ}
    (hTail : ∀ k ≥ N, ¬ A.activeSuccessfulAt k) :
    ∀ k ≥ N, A.g k = A.g N := by
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hStep :
          A.g (N + m + 1) = A.g (N + m) := by
        exact A.gradientSuccEq_of_notActiveSuccessful_exactStop hε hStutter
          (hTail (N + m) (Nat.le_add_right N m))
      -- Collapse one more tail step before reusing the induction hypothesis.
      calc
        A.g (N + (m + 1)) = A.g (N + m + 1) := by
          simp [Nat.add_assoc]
        _ = A.g (N + m) := hStep
        _ = A.g N := ih (Nat.le_add_right N m)

/-- Helper for Chapter06 Theorem 6.1.10: if only finitely many active-successful iterations
occur, then exact stopping and post-termination gradient stuttering force the gradient tail to be
eventually zero. -/
lemma eventually_eq_zeroGradient_of_finiteActiveSuccessful
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k)
    (hfinite : Set.Finite {k : ℕ | A.activeSuccessfulAt k}) :
    ∃ N : ℕ, ∀ k ≥ N, A.g k = 0 := by
  rcases A.existsSuccessFreeTailOfFiniteActiveSuccessful hfinite with ⟨N, hTail⟩
  refine ⟨N, ?_⟩
  -- Route correction: reuse the Theorem 6.1.8 small-radius contradiction, but now the
  -- eventually constant object is the gradient tail rather than the iterate tail.
  have hTailGrad :
      ∀ k ≥ N, A.g k = A.g N :=
    A.gradientEqAnchorOfGradientSuccessFreeTail hε hStutter hTail
  have hAnchorGradZero : A.g N = 0 := by
    by_contra hGradNe
    have hGradNormPos : 0 < ‖A.g N‖ := norm_pos_iff.mpr hGradNe
    have hZeroTailOfTerminated :
        ∀ {j : ℕ}, A.terminatedAt j → ∀ m : ℕ, A.g (j + m) = 0 := by
      intro j hj m
      induction m with
      | zero =>
          rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.gradientNormAt_eq, hε] at hj
          exact norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
      | succ m ih =>
          have hTermPrev : A.terminatedAt (j + m) := by
            rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.gradientNormAt_eq, hε, ih]
            simp
          have hStep : A.g (j + m + 1) = A.g (j + m) :=
            hStutter (j + m) hTermPrev
          calc
            A.g (j + (m + 1)) = A.g (j + m + 1) := by
              simp [Nat.add_assoc]
            _ = A.g (j + m) := hStep
            _ = 0 := ih
    have hActiveAll : ∀ k : ℕ, A.activeAt k := by
      intro k
      by_cases hkN : N ≤ k
      · rw [TrustRegionAlgorithm.activeAt_iff, hε, TrustRegionAlgorithm.gradientNormAt_eq,
          hTailGrad k hkN]
        exact hGradNormPos
      · by_contra hNotActive
        have hTerm : A.terminatedAt k := by
          rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.activeAt_iff, hε] at *
          exact le_of_not_gt hNotActive
        have hk_le_N : k ≤ N := Nat.le_of_lt (lt_of_not_ge hkN)
        rcases Nat.exists_eq_add_of_le hk_le_N with ⟨m, hm⟩
        have hZeroAtN : A.g N = 0 := by
          rw [hm]
          exact hZeroTailOfTerminated hTerm m
        exact hGradNe hZeroAtN
    have hTailActiveAndUnsuccessful :
        ∀ k ≥ N, A.activeAt k ∧ ¬ A.successfulAt k := by
      intro k hk
      have hNotSuccessful : ¬ A.successfulAt k := fun hSuccessful ↦
        hTail k hk ⟨hActiveAll k, hSuccessful⟩
      exact ⟨hActiveAll k, hNotSuccessful⟩
    have hDecay :
        ∀ m : ℕ, A.Δ (N + m) ≤ A.γ1 ^ m * A.Δ N :=
      A.radiusGeometricDecayOnSuccessFreeActiveTail hTailActiveAndUnsuccessful
    obtain ⟨δ, hδ, hThreshold⟩ :=
      A.existsVerySuccessfulThreshold_of_gradientLowerBound hGradNormPos
    obtain ⟨m, hm⟩ := A.exists_smallRadiusOfGeometricDecay hDecay hδ
    have hBound : ‖A.g N‖ ≤ A.gradientNormAt (N + m) := by
      rw [gradientNormAt_eq, hTailGrad _ (Nat.le_add_right N m)]
    have hVerySuccessful : A.verySuccessfulAt (N + m) :=
      (hThreshold _ (fun j _ ↦ hActiveAll j) hBound hm).1
    exact (hTailActiveAndUnsuccessful (N + m) (Nat.le_add_right N m)).2
      (le_trans A.eta1_le_eta2 hVerySuccessful)
  intro k hk
  -- Once the anchor gradient is zero, the success-free tail keeps every later gradient at zero.
  calc
    A.g k = A.g N := hTailGrad k hk
    _ = 0 := hAnchorGradZero

/-- Helper for Chapter06 Theorem 6.1.10: every point in the closure of the initial lower level set
lies in the open `C¹` neighborhood supplied by the convergence companion assumptions, so
`gradient f` is continuous there. -/
lemma continuousAt_gradient_of_mem_closure_initialLevelSet
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    {x : Point} (hx : x ∈ closure (lowerLevelSetOn Set.univ f A.x0)) :
    ContinuousAt (gradient f) x := by
  let hConv :
      TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
        f A.x0 A.subproblem A.s := inferInstance
  rcases hConv.exists_closureTrialNeighborhood with
    ⟨trialNeighborhood, hOpen, hSubset, hC1⟩
  -- Move the source-facing neighborhood package to the ambient continuity lemma from Chapter 2.
  exact continuousAt_gradient_of_contDiffOn f hOpen hC1 (hSubset hx)

/-- Helper for Chapter06 Theorem 6.1.10: every point of the initial lower level set already lies
in the closure-level `C¹` neighborhood supplied by the convergence companion assumptions, so
`gradient f` is continuous there. -/
lemma continuousAt_gradient_of_mem_initialLevelSet
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    {x : Point} (hx : x ∈ lowerLevelSetOn Set.univ f A.x0) :
    ContinuousAt (gradient f) x := by
  exact
    TrustRegionAlgorithm.continuousAt_gradient_of_mem_closure_initialLevelSet A
      (subset_closure hx)

/-- Helper for Chapter06 Theorem 6.1.10: if the recorded gradients do not converge to `0`, then
some positive lower bound on their norms occurs frequently. -/
lemma frequently_gradientNorm_ge_of_not_tendsto_zero
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hNot : ¬ Tendsto A.g atTop (nhds (0 : Point))) :
    ∃ ε > 0, ∃ᶠ k : ℕ in atTop, ε ≤ ‖A.g k‖ := by
  -- Failure of vector convergence to `0` forces failure of norm convergence to `0`.
  have hNotNorm :
      ¬ Tendsto (fun k : ℕ ↦ ‖A.g k‖) atTop (nhds (0 : ℝ)) := by
    intro hNorm
    apply hNot
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  rw [Metric.tendsto_nhds] at hNotNorm
  push Not at hNotNorm
  rcases hNotNorm with ⟨ε, hε, hFreq⟩
  refine ⟨ε, hε, ?_⟩
  exact hFreq.mono fun k hk ↦ by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk

/-- Helper for Chapter06 Theorem 6.1.10: if the recorded gradients do not converge to `0`, then
some positive lower bound persists along a strictly increasing subsequence. -/
lemma extractLargeGradientSubsequence_of_not_tendsto_zero
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hNot : ¬ Tendsto A.g atTop (nhds (0 : Point))) :
    ∃ ε > 0, ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i : ℕ, ε ≤ ‖A.g (t i)‖ := by
  obtain ⟨ε, hεPos, hFreqLarge⟩ :=
    A.frequently_gradientNorm_ge_of_not_tendsto_zero hNot
  obtain ⟨t, htMono, htLarge⟩ := Filter.extraction_of_frequently_atTop hFreqLarge
  refine ⟨ε, hεPos, t, htMono, ?_⟩
  intro i
  exact htLarge i

/-- Helper for Chapter06 Theorem 6.1.10: a point with gradient norm at least `2 ε` stays at
least `ε` away from every point whose gradient norm is below `ε`. -/
lemma le_norm_sub_of_gradientNorm_separation
    {u v : Point} {ε : ℝ}
    (hu : 2 * ε ≤ ‖u‖) (hv : ‖v‖ < ε) :
    ε ≤ ‖u - v‖ := by
  -- Rewrite `u` as `(u - v) + v` and use the triangle inequality once.
  have hTriangle : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      norm_add_le (u - v) v
  have hGap : ε ≤ ‖u - v‖ := by
    linarith
  exact hGap

/-- Helper for Chapter06 Theorem 6.1.10: on an exact-stop run with infinitely many
active-successful iterations, no terminated index can occur, so every iteration is active. -/
lemma activeAt_of_hasInfinitelyManySuccessfulIterations_exactStop
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.g (k + 1) = A.g k)
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    ∀ k : ℕ, A.activeAt k := by
  intro k
  by_contra hNotActive
  have hTerm : A.terminatedAt k := by
    rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.activeAt_iff, hε] at *
    exact le_of_not_gt hNotActive
  have hkZero : A.g k = 0 := by
    rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.gradientNormAt_eq, hε] at hTerm
    exact norm_eq_zero.mp (le_antisymm hTerm (norm_nonneg _))
  have hZeroTail : ∀ m : ℕ, A.g (k + m) = 0 := by
    intro m
    induction m with
    | zero =>
        simpa using hkZero
    | succ m ih =>
        have hTermKm : A.terminatedAt (k + m) := by
          rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.gradientNormAt_eq, hε, ih]
          simp
        have hStep : A.g (k + m + 1) = A.g (k + m) :=
          hStutter (k + m) hTermKm
        calc
          A.g (k + (m + 1)) = A.g (k + m + 1) := by
            simp [Nat.add_assoc]
          _ = A.g (k + m) := hStep
          _ = 0 := ih
  obtain ⟨j, hjSuccessful, hjgt⟩ := Set.Infinite.exists_gt hSuccessful k
  have hjZero : A.g j = 0 := by
    rcases Nat.exists_eq_add_of_le (Nat.le_of_lt hjgt) with ⟨m, rfl⟩
    exact hZeroTail m
  have hNotActiveJ : ¬ A.activeAt j := by
    rw [TrustRegionAlgorithm.activeAt_iff, TrustRegionAlgorithm.gradientNormAt_eq, hε, hjZero]
    simp
  exact hNotActiveJ hjSuccessful.1

/-- Helper for Chapter06 Theorem 6.1.10: once every iteration is active, the accepted/rejected
update rule keeps all iterates in the canonical lower level set `lowerLevelSetOn Set.univ f A.x0`.
-/
lemma x_mem_lowerLevelSetOn_univ_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k) :
    ∀ k : ℕ, A.x k ∈ lowerLevelSetOn Set.univ f A.x0 := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate is the anchor point of the lower level set.
      rw [A.x_zero, mem_lowerLevelSetOn]
      simp
  | succ k ih =>
      by_cases hSuccessful : A.successfulAt k
      · -- Successful active steps realize an actual objective decrease.
        have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
          A.predictedReduction_pos_of_activeAt k (hActive k)
        have hActualLower :
            A.η1 * (A.subproblem k).predictedReduction (A.s k) ≤
              TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
          have hSuccessful' :
              A.η1 ≤
                TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
                  (A.subproblem k).predictedReduction (A.s k) := by
            simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.successfulAt,
              A.ratio_eq k (hActive k),
              TrustRegionSubproblem.reductionRatio_eq] using hSuccessful
          exact (le_div_iff₀ hPredPos).mp hSuccessful'
        have hActualPos :
            0 < TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
          exact lt_of_lt_of_le (mul_pos A.eta1_pos hPredPos) hActualLower
        have hDecrease : f (A.x k + A.s k) ≤ f (A.x k) := by
          have hActualNonneg :
              0 ≤ TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) :=
            le_of_lt hActualPos
          simpa [TrustRegionSubproblem.actualReduction_eq_sub] using
            (sub_nonneg.mp hActualNonneg)
        have hxSucc : A.x (k + 1) = A.x k + A.s k := by
          rw [A.iterate_update k (hActive k)]
          exact if_pos hSuccessful
        rw [mem_lowerLevelSetOn] at ih ⊢
        constructor
        · simp
        · calc
            f (A.x (k + 1)) = f (A.x k + A.s k) := by rw [hxSucc]
            _ ≤ f (A.x k) := hDecrease
            _ ≤ f A.x0 := ih.2
      · -- Rejected active steps keep the iterate fixed, so the lower-level-set membership persists.
        have hxSucc : A.x (k + 1) = A.x k := by
          rw [A.iterate_update k (hActive k)]
          exact if_neg hSuccessful
        simpa [hxSucc] using ih

/-- Helper for Chapter06 Theorem 6.1.10: every active successful iteration produces a strict
objective decrease. -/
lemma objective_strictDecrease_of_activeSuccessful
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {k : ℕ} (hk : A.activeAt k) (hSuccessful : A.successfulAt k) :
    f (A.x (k + 1)) < f (A.x k) := by
  -- Successful iterations compare the actual reduction to a positive fraction of the predicted
  -- reduction, so the accepted iterate strictly lowers the objective.
  have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
    A.predictedReduction_pos_of_activeAt k hk
  have hActualLower :
      A.η1 * (A.subproblem k).predictedReduction (A.s k) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hSuccessful' :
        A.η1 ≤
          TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
            (A.subproblem k).predictedReduction (A.s k) := by
      simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.successfulAt,
        A.ratio_eq k hk, TrustRegionSubproblem.reductionRatio_eq] using hSuccessful
    exact (le_div_iff₀ hPredPos).mp hSuccessful'
  have hActualPos :
      0 < TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    exact lt_of_lt_of_le (mul_pos A.eta1_pos hPredPos) hActualLower
  have hxSucc : A.x (k + 1) = A.x k + A.s k := by
    rw [A.iterate_update k hk]
    exact if_pos hSuccessful
  have hDrop :
      f (A.x k + A.s k) < f (A.x k) := by
    simpa [TrustRegionSubproblem.actualReduction_eq_sub, sub_pos] using hActualPos
  simpa [hxSucc] using hDrop

/-- Helper for Chapter06 Theorem 6.1.10: once every iteration is active, the objective values are
nonincreasing along the run. -/
lemma objective_nonincreasing_succ_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k) (k : ℕ) :
    f (A.x (k + 1)) ≤ f (A.x k) := by
  by_cases hSuccessful : A.successfulAt k
  · -- A successful active step strictly lowers the objective,
    -- hence in particular does not raise it.
    exact le_of_lt (A.objective_strictDecrease_of_activeSuccessful (hActive k) hSuccessful)
  · -- A rejected active step keeps the iterate fixed, so the objective value is unchanged.
    have hxSucc : A.x (k + 1) = A.x k := by
      rw [A.iterate_update k (hActive k)]
      exact if_neg hSuccessful
    simp [hxSucc]

/-- Helper for Chapter06 Theorem 6.1.10: if every iteration is active, each later objective value
stays below its earlier anchor value. -/
lemma objective_le_anchor_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k) :
    ∀ {N k : ℕ}, N ≤ k → f (A.x k) ≤ f (A.x N) := by
  intro N k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  induction m with
  | zero =>
      simp
  | succ m ih =>
      -- Apply one monotonicity step and then reuse the anchored tail estimate.
      calc
        f (A.x (N + (m + 1))) = f (A.x (N + m + 1)) := by
          simp [Nat.add_assoc]
        _ ≤ f (A.x (N + m)) := A.objective_nonincreasing_succ_of_allActive hActive (N + m)
        _ ≤ f (A.x N) := ih (Nat.le_add_right N m)

/-- Helper for Chapter06 Theorem 6.1.10: infinitely many active successful iterations force the
objective tail into a strict lower level set below the initial value `f A.x0`. -/
lemma exists_strictLowerLevel_tail_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    ∃ N : ℕ, ∀ k ≥ N, f (A.x k) < f A.x0 := by
  obtain ⟨j, hj, _⟩ := Set.Infinite.exists_gt hSuccessful 0
  have hxLevel :
      ∀ k : ℕ, A.x k ∈ lowerLevelSetOn Set.univ f A.x0 :=
    A.x_mem_lowerLevelSetOn_univ_of_allActive hActive
  refine ⟨j + 1, ?_⟩
  intro k hk
  have hAnchorLe : f (A.x k) ≤ f (A.x (j + 1)) :=
    A.objective_le_anchor_of_allActive hActive hk
  have hStrictAnchor : f (A.x (j + 1)) < f A.x0 := by
    have hDrop : f (A.x (j + 1)) < f (A.x j) :=
      A.objective_strictDecrease_of_activeSuccessful hj.1 hj.2
    exact lt_of_lt_of_le hDrop (hxLevel j).2
  exact lt_of_le_of_lt hAnchorLe hStrictAnchor

/-- Helper for Chapter06 Theorem 6.1.10: infinitely many active successful iterations give an
anchored strict tail lower-level set inside the original level set. -/
lemma exists_tailAnchorLevelSet_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations) :
    ∃ N : ℕ,
      f (A.x N) < f A.x0 ∧
        ∀ k ≥ N, A.x k ∈ lowerLevelSetOn (lowerLevelSetOn Set.univ f A.x0) f (A.x N) := by
  obtain ⟨N, hStrictTail⟩ :=
    A.exists_strictLowerLevel_tail_of_allActive hActive hSuccessful
  have hxLevel :
      ∀ k : ℕ, A.x k ∈ lowerLevelSetOn Set.univ f A.x0 :=
    A.x_mem_lowerLevelSetOn_univ_of_allActive hActive
  refine ⟨N, hStrictTail N le_rfl, ?_⟩
  intro k hk
  -- Package the original level-set membership together with the anchored objective bound.
  refine ⟨hxLevel k, ?_⟩
  exact A.objective_le_anchor_of_allActive hActive hk

/-- Helper for Chapter06 Theorem 6.1.10: if the gradient norm is bounded below by `ε` at an
active successful iteration, then the actual objective drop admits the source lower bound from
Theorem `6.1.9`. -/
lemma objectiveDropLowerBound_of_activeSuccessful_of_gradientNorm_ge
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {β ε : ℝ}
    (hβpos : 0 < β)
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β)
    {k : ℕ} (hk : A.activeAt k) (hSuccessful : A.successfulAt k)
    (hε_nonneg : 0 ≤ ε)
    (hε : ε ≤ A.gradientNormAt k) :
    ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β) ≤
      f (A.x k) - f (A.x (k + 1)) := by
  have hPredRaw :
      (if _ : (A.subproblem k).hessianOperatorNorm = 0 then
          (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k * A.Δ k
        else
          (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm)) ≤
        (A.subproblem k).predictedReduction (A.s k) := by
    simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.gradientNormAt_eq] using
      (A.subproblem k).predictedReductionLowerBound_ofApproximateSolution
        A.β₂ (A.s k) A.beta2_mem (A.step_isApproximateSolution_of_activeAt k hk)
  have hCoeffNonneg : 0 ≤ (1 / 2 : ℝ) * A.β₂ := by
    nlinarith [A.beta2_mem.1]
  have hPredLower :
      ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β) ≤
        (A.subproblem k).predictedReduction (A.s k) := by
    by_cases hB : (A.subproblem k).hessianOperatorNorm = 0
    · have hMinNonneg : 0 ≤ min (A.Δ k) (ε / β) := by
        refine le_min (A.delta_mem k).1.le ?_
        exact div_nonneg hε_nonneg hβpos.le
      have hScaled :
          ε * min (A.Δ k) (ε / β) ≤ A.gradientNormAt k * A.Δ k := by
        have hMinLe : min (A.Δ k) (ε / β) ≤ A.Δ k := min_le_left _ _
        have hStep1 :
            ε * min (A.Δ k) (ε / β) ≤ ε * A.Δ k := by
          exact mul_le_mul_of_nonneg_left hMinLe hε_nonneg
        have hStep2 :
            ε * A.Δ k ≤ A.gradientNormAt k * A.Δ k := by
          exact mul_le_mul_of_nonneg_right hε (A.delta_mem k).1.le
        exact le_trans hStep1 hStep2
      calc
        ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)
            = ((1 / 2 : ℝ) * A.β₂) * (ε * min (A.Δ k) (ε / β)) := by ring
        _ ≤ ((1 / 2 : ℝ) * A.β₂) * (A.gradientNormAt k * A.Δ k) := by
          exact mul_le_mul_of_nonneg_left hScaled hCoeffNonneg
        _ = (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k * A.Δ k := by ring
        _ ≤ (A.subproblem k).predictedReduction (A.s k) := by
          simpa [hB] using hPredRaw
    · have hNormB_nonneg : 0 ≤ (A.subproblem k).hessianOperatorNorm := by
        simpa [TrustRegionSubproblem.hessianOperatorNorm_eq] using
          (norm_nonneg (A.subproblem k).hessianApprox)
      have hNormB_pos : 0 < (A.subproblem k).hessianOperatorNorm :=
        lt_of_le_of_ne hNormB_nonneg (Ne.symm hB)
      have hQuotLe :
          ε / β ≤ A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm := by
        have hFirst :
            ε / β ≤ ε / (A.subproblem k).hessianOperatorNorm := by
          exact div_le_div_of_nonneg_left hε_nonneg hNormB_pos (hhessian k)
        have hSecond :
            ε / (A.subproblem k).hessianOperatorNorm ≤
              A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm := by
          exact div_le_div_of_nonneg_right hε hNormB_nonneg
        exact le_trans hFirst hSecond
      have hMinNonneg :
          0 ≤ min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        refine le_min (A.delta_mem k).1.le ?_
        have hGradNonneg : 0 ≤ A.gradientNormAt k := by
          simp [TrustRegionAlgorithm.gradientNormAt_eq]
        exact div_nonneg hGradNonneg hNormB_nonneg
      have hScaled :
          ε * min (A.Δ k) (ε / β) ≤
            A.gradientNormAt k *
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        have hMinLe :
            min (A.Δ k) (ε / β) ≤
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
          exact min_le_min_left _ hQuotLe
        have hStep1 :
            ε * min (A.Δ k) (ε / β) ≤
              ε * min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
          exact mul_le_mul_of_nonneg_left hMinLe hε_nonneg
        have hStep2 :
            ε * min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) ≤
              A.gradientNormAt k *
                min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
          exact mul_le_mul_of_nonneg_right hε hMinNonneg
        exact le_trans hStep1 hStep2
      calc
        ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)
            = ((1 / 2 : ℝ) * A.β₂) * (ε * min (A.Δ k) (ε / β)) := by ring
        _ ≤ ((1 / 2 : ℝ) * A.β₂) *
            (A.gradientNormAt k *
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm)) := by
          exact mul_le_mul_of_nonneg_left hScaled hCoeffNonneg
        _ = (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by ring
        _ ≤ (A.subproblem k).predictedReduction (A.s k) := by
          simpa [hB] using hPredRaw
  have hActualLower :
      A.η1 * (A.subproblem k).predictedReduction (A.s k) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hSuccessful' :
        A.η1 ≤
          TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
            (A.subproblem k).predictedReduction (A.s k) := by
      simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.successfulAt,
        A.ratio_eq k hk, TrustRegionSubproblem.reductionRatio_eq] using hSuccessful
    have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
      A.predictedReduction_pos_of_activeAt k hk
    exact (le_div_iff₀ hPredPos).mp hSuccessful'
  have hScaledActual :
      A.η1 * (((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hScale :
        A.η1 * (((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)) ≤
          A.η1 * (A.subproblem k).predictedReduction (A.s k) := by
      exact mul_le_mul_of_nonneg_left hPredLower A.eta1_pos.le
    exact le_trans hScale hActualLower
  have hxSucc : A.x (k + 1) = A.x k + A.s k := by
    rw [A.iterate_update k hk]
    exact if_pos hSuccessful
  calc
    ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β)
        = A.η1 * (((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)) := by ring
    _ ≤ TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := hScaledActual
    _ = f (A.x k) - f (A.x (k + 1)) := by
      simp [TrustRegionSubproblem.actualReduction_eq_sub, hxSucc]

/-- Helper for Chapter06 Theorem 6.1.10: once indices with `A.gradientNormAt k < ε` occur
frequently, every large-gradient subsequence admits a first later index where the gradient norm
drops below `ε`, and the intermediate window keeps norm at least `ε`. -/
lemma firstLaterSmallGradientIndex
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {ε : ℝ}
    {t : ℕ → ℕ}
    (htLarge : ∀ i : ℕ, ε ≤ ‖A.g (t i)‖)
    (hFreqSmall : ∃ᶠ k : ℕ in atTop, A.gradientNormAt k < ε) :
    ∃ l : ℕ → ℕ,
      (∀ i : ℕ, t i < l i) ∧
      (∀ i : ℕ, ‖A.g (l i)‖ < ε) ∧
      (∀ i k : ℕ, t i ≤ k → k < l i → ε ≤ ‖A.g k‖) := by
  have hExists : ∀ i : ℕ, ∃ k : ℕ, t i < k ∧ A.gradientNormAt k < ε := by
    intro i
    by_contra hNo
    have hEventuallyGe : ∀ᶠ k : ℕ in atTop, ε ≤ A.gradientNormAt k := by
      filter_upwards [Filter.eventually_gt_atTop (t i)] with k hkGt
      by_contra hkSmall
      exact hNo ⟨k, hkGt, lt_of_not_ge hkSmall⟩
    have hEventuallyNotSmall : ∀ᶠ k : ℕ in atTop, ¬ A.gradientNormAt k < ε := by
      filter_upwards [hEventuallyGe] with k hkGe
      exact not_lt_of_ge hkGe
    exact hFreqSmall hEventuallyNotSmall
  let l : ℕ → ℕ := fun i ↦ Nat.find (hExists i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    simpa [l] using (Nat.find_spec (hExists i)).1
  · intro i
    simpa [TrustRegionAlgorithm.gradientNormAt_eq] using
      (show A.gradientNormAt (l i) < ε by simpa [l] using (Nat.find_spec (hExists i)).2)
  · intro i k hkLeft hkRight
    by_cases hEq : k = t i
    · simpa [hEq] using htLarge i
    · have hkStrict : t i < k := lt_of_le_of_ne hkLeft (Ne.symm hEq)
      by_contra hkSmall
      have hkWitness : t i < k ∧ A.gradientNormAt k < ε := by
        exact ⟨hkStrict, by simpa [TrustRegionAlgorithm.gradientNormAt_eq] using hkSmall⟩
      have hMin : l i ≤ k :=
        Nat.find_min' (hExists i) hkWitness
      exact (not_le_of_gt hkRight) hMin

/-- Helper for Chapter06 Theorem 6.1.10: a uniform upper bound on `A.gradientNormAt` gives the
`IsCoboundedUnder (· ≥ ·)` side condition needed by the liminf API. -/
lemma gradientNorm_isCoboundedUnder_of_uniformBound
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {G : ℝ}
    (hG : ∀ k : ℕ, A.gradientNormAt k ≤ G) :
    IsCoboundedUnder (· ≥ ·) atTop A.gradientNormAt := by
  -- A pointwise upper bound is exactly the eventual upper bound required by `isCoboundedUnder`.
  exact isCoboundedUnder_ge_of_le atTop hG

/-- Helper for Chapter06 Theorem 6.1.10: gradient norms are globally nonnegative, so they satisfy
the lower-bound side condition required by the real-valued `liminf` API. -/
lemma gradientNorm_isBoundedUnder_nonneg
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f) :
    IsBoundedUnder (· ≥ ·) atTop A.gradientNormAt := by
  -- The norm formula makes `0` a global lower bound for every stage.
  refine ⟨0, ?_⟩
  exact Filter.eventually_map.2 <| Filter.Eventually.of_forall fun k ↦ by
    simpa [TrustRegionAlgorithm.gradientNormAt_eq] using (norm_nonneg (A.g k))

/-- Helper for Chapter06 Theorem 6.1.10: once `liminf A.gradientNormAt = 0`, any positive
threshold occurs frequently below that level as soon as the gradient norms admit a uniform upper
bound. -/
lemma frequently_smallGradient_of_liminf_zero
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {ε : ℝ}
    (hε : 0 < ε)
    (hLiminf : liminf A.gradientNormAt atTop = 0)
    {G : ℝ}
    (hG : ∀ k : ℕ, A.gradientNormAt k ≤ G) :
    ∃ᶠ k : ℕ in atTop, A.gradientNormAt k < ε := by
  have hCobdd : IsCoboundedUnder (· ≥ ·) atTop A.gradientNormAt :=
    A.gradientNorm_isCoboundedUnder_of_uniformBound hG
  have hBdd : IsBoundedUnder (· ≥ ·) atTop A.gradientNormAt :=
    A.gradientNorm_isBoundedUnder_nonneg
  have hLiminfLe : liminf A.gradientNormAt atTop ≤ 0 := by
    simpa [hLiminf]
  -- Route correction: use `liminf_le_iff` directly, so the only remaining analytic input is the
  -- concrete upper bound for `A.gradientNormAt`.
  have hFrequentlyBelow :
      ∀ y > (0 : ℝ), ∃ᶠ k : ℕ in atTop, A.gradientNormAt k < y :=
    (liminf_le_iff hCobdd hBdd).1 hLiminfLe
  exact hFrequentlyBelow ε hε

/-- Helper for Chapter06 Theorem 6.1.10: a finite set of natural-number indices has an empty
tail. -/
lemma exists_tail_not_mem_of_finite
    {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ k ≥ N, k ∉ S := by
  classical
  by_cases hNonempty : S.Nonempty
  · rcases Set.exists_max_image S id hS hNonempty with ⟨m, hm, hmax⟩
    refine ⟨m + 1, ?_⟩
    intro k hk hkS
    exact (Nat.not_succ_le_self m) (le_trans hk (hmax k hkS))
  · refine ⟨0, ?_⟩
    intro k _ hkS
    exact hNonempty ⟨k, hkS⟩

/-- Helper for Chapter06 Theorem 6.1.10: a uniform positive objective drop on infinitely many
indices contradicts a lower bound on the objective range. -/
lemma finite_of_uniform_positive_drop
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hActive : ∀ k : ℕ, A.activeAt k)
    (hObjectiveRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (A.x k)))
    {S : Set ℕ} {c : ℝ}
    (hc : 0 < c)
    (hDrop : ∀ k : ℕ, k ∈ S → c ≤ f (A.x k) - f (A.x (k + 1))) :
    S.Finite := by
  classical
  by_contra hSinf
  have hChoose : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ k ∈ S := by
    intro m
    obtain ⟨k, hkS, hkm⟩ := Set.Infinite.exists_gt hSinf m
    exact ⟨k, hkm, hkS⟩
  let t : ℕ → ℕ :=
    Nat.rec (Classical.choose (hChoose 0)) fun m tm ↦ Classical.choose (hChoose tm)
  have ht_mem : ∀ m : ℕ, t m ∈ S := by
    intro m
    induction m with
    | zero =>
        simpa [t] using (Classical.choose_spec (hChoose 0)).2
    | succ m ih =>
        simpa [t] using (Classical.choose_spec (hChoose (t m))).2
  have ht_step : ∀ m : ℕ, t m < t (m + 1) := by
    intro m
    simpa [t] using (Classical.choose_spec (hChoose (t m))).1
  have ht_bound :
      ∀ m : ℕ, f (A.x (t m + 1)) ≤ f A.x0 - (((m : ℕ) : ℝ) + 1) * c := by
    intro m
    induction m with
    | zero =>
        have hDrop0 : c ≤ f (A.x (t 0)) - f (A.x (t 0 + 1)) :=
          hDrop (t 0) (ht_mem 0)
        have hAnchorAtZero : f (A.x (t 0)) ≤ f (A.x 0) :=
          A.objective_le_anchor_of_allActive hActive (Nat.zero_le _)
        have hAnchor : f (A.x (t 0)) ≤ f A.x0 := by
          simpa [A.x_zero] using hAnchorAtZero
        have hStep : f (A.x (t 0 + 1)) ≤ f (A.x (t 0)) - c := by
          linarith
        calc
          f (A.x (t 0 + 1)) ≤ f (A.x (t 0)) - c := hStep
          _ ≤ f A.x0 - c := by linarith
          _ = f A.x0 - (((0 : ℕ) : ℝ) + 1) * c := by norm_num
    | succ m ih =>
        have hMonotone :
            f (A.x (t (m + 1))) ≤ f (A.x (t m + 1)) := by
          exact A.objective_le_anchor_of_allActive hActive
            (Nat.succ_le_of_lt (ht_step m))
        have hDropNext :
            c ≤ f (A.x (t (m + 1))) - f (A.x (t (m + 1) + 1)) :=
          hDrop (t (m + 1)) (ht_mem (m + 1))
        have hStep :
            f (A.x (t (m + 1) + 1)) ≤ f (A.x (t (m + 1))) - c := by
          linarith
        calc
          f (A.x (t (m + 1) + 1)) ≤ f (A.x (t (m + 1))) - c := hStep
          _ ≤ f (A.x (t m + 1)) - c := sub_le_sub_right hMonotone c
          _ ≤ (f A.x0 - (((m : ℕ) : ℝ) + 1) * c) - c := sub_le_sub_right ih c
          _ = f A.x0 - ((((m : ℕ) : ℝ) + 1) + 1) * c := by ring
          _ = f A.x0 - (((m + 1 : ℕ) : ℝ) + 1) * c := by norm_num
  rcases hObjectiveRangeBddBelow with ⟨b, hb⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((f A.x0 - b) / c)
  have hLarge : f A.x0 - (((M : ℕ) : ℝ) + 1) * c < b := by
    have hMsucc : ((f A.x0 - b) / c) < (((M : ℕ) : ℝ) + 1) := by
      simpa using lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    have hMc : f A.x0 - (((M : ℕ) : ℝ) + 1) * c < f A.x0 - ((f A.x0 - b) / c) * c := by
      have hReal : (((f A.x0 - b) / c) : ℝ) * c < ((((M : ℕ) : ℝ) + 1) : ℝ) * c := by
        exact mul_lt_mul_of_pos_right hMsucc hc
      linarith
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hCancel : f A.x0 - ((f A.x0 - b) / c) * c = b := by
      field_simp [hc_ne]
      ring
    linarith [hMc]
  have hbSeq : b ≤ f (A.x (t M + 1)) :=
    hb ⟨t M + 1, rfl⟩
  have hUpper : f (A.x (t M + 1)) ≤ f A.x0 - (((M : ℕ) : ℝ) + 1) * c :=
    ht_bound M
  linarith

/-- Helper for Chapter06 Theorem 6.1.10: if all iterations stay active, the objective range is
bounded below by the lower bound already available on the initial lower level set. -/
lemma objectiveRange_bddBelow_of_allActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    (hActive : ∀ k : ℕ, A.activeAt k) :
    BddBelow (Set.range fun k : ℕ ↦ f (A.x k)) := by
  have hObjectiveLowerBound :
      BddBelow (f '' lowerLevelSetOn Set.univ f A.x0) :=
    TrustRegionAlgorithm.objectiveLowerBound_of_gradientConvergence
      (f := f) (x0 := A.x0) (subproblem := A.subproblem) (s := A.s)
  rcases hObjectiveLowerBound with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  rintro y ⟨k, rfl⟩
  exact hb ⟨A.x k, A.x_mem_lowerLevelSetOn_univ_of_allActive hActive k, rfl⟩

/-- Helper for Chapter06 Theorem 6.1.10: large-gradient successful iterations with radius bounded
below by a positive threshold force a uniform positive objective drop, so only finitely many can
occur. -/
lemma finiteActiveSuccessful_of_gradientNorm_ge_and_radius_ge
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    (hActive : ∀ k : ℕ, A.activeAt k)
    {β ε δ : ℝ}
    (hβpos : 0 < β) (hεpos : 0 < ε)
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β)
    (hδ : 0 < δ) :
    ({k : ℕ | A.activeSuccessfulAt k ∧ ε ≤ A.gradientNormAt k ∧ δ ≤ A.Δ k}).Finite := by
  have hRangeBddBelow :=
    TrustRegionAlgorithm.objectiveRange_bddBelow_of_allActive A hActive
  let c : ℝ := ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min δ (ε / β)
  have hCoeffPos : 0 < (1 / 2 : ℝ) * A.η1 * A.β₂ * ε := by
    have hHalfPos : 0 < (1 / 2 : ℝ) := by norm_num
    exact mul_pos (mul_pos (mul_pos hHalfPos A.eta1_pos) A.beta2_mem.1) hεpos
  have hMinPos : 0 < min δ (ε / β) := by
    refine lt_min_iff.mpr ?_
    constructor
    · exact hδ
    · exact div_pos hεpos hβpos
  have hc : 0 < c := by
    exact mul_pos hCoeffPos hMinPos
  let S : Set ℕ := {k : ℕ | A.activeSuccessfulAt k ∧ ε ≤ A.gradientNormAt k ∧ δ ≤ A.Δ k}
  have hCoeffNonneg : 0 ≤ (1 / 2 : ℝ) * A.η1 * A.β₂ * ε := by
    exact le_of_lt hCoeffPos
  have hDrop :
      ∀ k : ℕ, k ∈ S → c ≤ f (A.x k) - f (A.x (k + 1)) := by
    intro k hkS
    rcases hkS with ⟨hkActiveSuccessful, hkGrad, hkδ⟩
    have hBase :=
      A.objectiveDropLowerBound_of_activeSuccessful_of_gradientNorm_ge
        hβpos hhessian hkActiveSuccessful.1 hkActiveSuccessful.2 hεpos.le hkGrad
    have hMinLe : min δ (ε / β) ≤ min (A.Δ k) (ε / β) := by
      exact min_le_min hkδ le_rfl
    have hScale :
        c ≤ ((1 / 2 : ℝ) * A.η1 * A.β₂ * ε) * min (A.Δ k) (ε / β) := by
      exact mul_le_mul_of_nonneg_left hMinLe hCoeffNonneg
    exact le_trans hScale hBase
  simpa [S, c] using A.finite_of_uniform_positive_drop hActive hRangeBddBelow hc hDrop

/-- Helper for Chapter06 Theorem 6.1.10: on an exact-stop run with infinitely many successful
iterations, every positive threshold is attained frequently by small gradient norms. This is the
Theorem `6.1.9` bridge used by the source proof after the large-gradient subsequence is chosen. -/
lemma frequently_smallGradient_of_hasInfinitelyManySuccessfulIterations_exactStop
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0Step6SourceFaithful A.toTrustRegionAlgorithm]
    (hSuccessful : A.hasInfinitelyManySuccessfulIterations)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, A.gradientNormAt k < ε := by
  by_contra hn
  apply noPositiveEventualLowerBound_gradientNorm A hSuccessful ε hε
  simpa using hn

/-- Helper for Chapter06 Theorem 6.1.10: convergence of an iterate subsequence to a cluster point
in the closure of the initial lower level set transports to convergence of the recorded gradients
to the ambient gradient at that point. -/
lemma gradientSubsequence_tendsto_gradientAtCluster
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    {xBar : Point} {s : ℕ → ℕ}
    (hxBar : xBar ∈ closure (lowerLevelSetOn Set.univ f A.x0))
    (hsTendsto : Tendsto (fun i ↦ A.x (s i)) atTop (nhds xBar)) :
    Tendsto (fun i ↦ A.g (s i)) atTop (nhds (gradient f xBar)) := by
  have hGradTendsto :
      Tendsto (fun i ↦ gradient f (A.x (s i))) atTop (nhds (gradient f xBar)) := by
    have hCont :
        Tendsto (gradient f) (nhds xBar) (nhds (gradient f xBar)) :=
      (TrustRegionAlgorithm.continuousAt_gradient_of_mem_closure_initialLevelSet A hxBar).tendsto
    exact hCont.comp hsTendsto
  have hGradEq :
      (fun i ↦ A.g (s i)) = fun i ↦ gradient f (A.x (s i)) := by
    funext i
    symm
    simpa using (A.hasGradientAt (s i)).gradient
  rw [hGradEq]
  exact hGradTendsto

/-- Helper for Chapter06 Theorem 6.1.10: once every window `[t i, l i)` stays above a positive
gradient threshold, the iterate gap between the window endpoints tends to `0`. -/
lemma tendsto_iterateGap_zero_of_firstLaterSmallGradient
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    (hActive : ∀ k : ℕ, A.activeAt k)
    {δ : ℝ} (hδpos : 0 < δ)
    {t l : ℕ → ℕ}
    (htMono : StrictMono t)
    (hlt : ∀ i : ℕ, t i < l i)
    (hWindow :
      ∀ i k : ℕ, t i ≤ k → k < l i → δ ≤ ‖A.g k‖) :
    Tendsto (fun i ↦ ‖A.x (t i) - A.x (l i)‖) atTop (nhds 0) := by
  let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
  obtain ⟨β0, hβ0_nonneg, hhessian0⟩ := hA0.hessianBound_nonneg
  let β : ℝ := β0 + 1
  have hβpos : 0 < β := by
    dsimp [β]
    linarith
  have hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β := by
    intro k
    dsimp [β]
    linarith [hhessian0 k]
  have hBadFinite :
      ({k : ℕ | A.activeSuccessfulAt k ∧ δ ≤ A.gradientNormAt k ∧ δ / β ≤ A.Δ k}).Finite := by
    simpa [TrustRegionAlgorithm.gradientNormAt_eq] using
      TrustRegionAlgorithm.finiteActiveSuccessful_of_gradientNorm_ge_and_radius_ge A
        hActive hβpos hδpos hhessian (div_pos hδpos hβpos)
  obtain ⟨Nbad, hBadTail⟩ := TrustRegionAlgorithm.exists_tail_not_mem_of_finite hBadFinite
  have hObjectiveAntitone : Antitone (fun k : ℕ ↦ f (A.x k)) :=
    antitone_nat_of_succ_le fun k ↦ A.objective_nonincreasing_succ_of_allActive hActive k
  have hRangeBddBelow := TrustRegionAlgorithm.objectiveRange_bddBelow_of_allActive A hActive
  have hObjectiveTendsto :
      Tendsto (fun k : ℕ ↦ f (A.x k)) atTop (nhds (⨅ k, f (A.x k))) := by
    exact tendsto_atTop_ciInf hObjectiveAntitone hRangeBddBelow
  have hlTendsto : Tendsto l atTop atTop := by
    exact tendsto_atTop_mono
      (fun i ↦ le_trans (htMono.id_le i) (Nat.le_of_lt (hlt i))) tendsto_id
  have hObjectiveGapZero :
      Tendsto (fun i ↦ f (A.x (t i)) - f (A.x (l i))) atTop (nhds 0) := by
    simpa using
      (hObjectiveTendsto.comp htMono.tendsto_atTop).sub (hObjectiveTendsto.comp hlTendsto)
  let c : ℝ := (1 / 2 : ℝ) * A.η1 * A.β₂ * δ
  have hcpos : 0 < c := by
    dsimp [c]
    have hHalfPos : 0 < (1 / 2 : ℝ) := by norm_num
    exact mul_pos (mul_pos (mul_pos hHalfPos A.eta1_pos) A.beta2_mem.1) hδpos
  have hPartialDrop :
      ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (f (A.x k) - f (A.x (k + 1))) = f A.x0 - f (A.x n) := by
    intro n
    induction n with
    | zero =>
        simp [A.x_zero]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hTelescoping :
      ∀ {m n : ℕ}, m ≤ n →
        ∑ k ∈ Finset.Ico m n, (f (A.x k) - f (A.x (k + 1))) = f (A.x m) - f (A.x n) := by
    intro m n hmn
    rw [Finset.sum_Ico_eq_sub _ hmn, hPartialDrop, hPartialDrop]
    ring
  have hEventuallyLe :
      ∀ᶠ i : ℕ in atTop,
        ‖A.x (t i) - A.x (l i)‖ ≤
          (1 / c) * (f (A.x (t i)) - f (A.x (l i))) := by
    refine Filter.eventually_atTop.2 ?_
    refine ⟨Nbad, ?_⟩
    intro i hi
    have htiN : Nbad ≤ t i := le_trans hi (htMono.id_le i)
    have hDistBound :
        dist (A.x (t i)) (A.x (l i)) ≤
          ∑ k ∈ Finset.Ico (t i) (l i),
            (1 / c) * (f (A.x k) - f (A.x (k + 1))) := by
      refine dist_le_Ico_sum_of_dist_le (Nat.le_of_lt (hlt i)) ?_
      intro k hkLeft hkRight


      by_cases hSuccessful : A.successfulAt k
      · have hkGrad : δ ≤ A.gradientNormAt k := by
          simpa [TrustRegionAlgorithm.gradientNormAt_eq] using hWindow i k hkLeft hkRight
        have hkNotBad :
            k ∉ {k : ℕ | A.activeSuccessfulAt k ∧ δ ≤ A.gradientNormAt k ∧ δ / β ≤ A.Δ k} :=
          hBadTail k (le_trans htiN hkLeft)
        have hkDeltaSmall : A.Δ k < δ / β := by
          by_contra hkNotSmall
          exact hkNotBad ⟨⟨hActive k, hSuccessful⟩, hkGrad, le_of_not_gt hkNotSmall⟩
        have hMinEq : min (A.Δ k) (δ / β) = A.Δ k :=
          min_eq_left (le_of_lt hkDeltaSmall)
        have hDropLower :
            c * A.Δ k ≤ f (A.x k) - f (A.x (k + 1)) := by
          have hBase :=
            A.objectiveDropLowerBound_of_activeSuccessful_of_gradientNorm_ge
              hβpos hhessian (hActive k) hSuccessful hδpos.le hkGrad
          simpa [c, hMinEq, mul_assoc] using hBase
        have hDeltaLe :
            A.Δ k ≤ (1 / c) * (f (A.x k) - f (A.x (k + 1))) := by
          have hDiv :
              A.Δ k ≤ (f (A.x k) - f (A.x (k + 1))) / c := by
            rw [le_div_iff₀ hcpos]
            simpa [mul_comm, mul_left_comm, mul_assoc] using hDropLower
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hDiv
        have hxSucc : A.x (k + 1) = A.x k + A.s k := by
          rw [A.iterate_update k (hActive k)]
          exact if_pos hSuccessful
        calc
          dist (A.x k) (A.x (k + 1)) = ‖A.s k‖ := by
            simp [dist_eq_norm, hxSucc, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
          _ ≤ A.Δ k := A.step_feasible_of_activeAt k (hActive k)
          _ ≤ (1 / c) * (f (A.x k) - f (A.x (k + 1))) := hDeltaLe
      · have hxReject : A.x (k + 1) = A.x k := by
          rw [A.iterate_update k (hActive k)]
          exact if_neg hSuccessful
        have hDropZero : f (A.x k) - f (A.x (k + 1)) = 0 := by
          simp [hxReject]
        simp [dist_eq_norm, hxReject, hDropZero]
    have hSumEq :
        ∑ k ∈ Finset.Ico (t i) (l i),
          (1 / c) * (f (A.x k) - f (A.x (k + 1))) =
          (1 / c) * (f (A.x (t i)) - f (A.x (l i))) := by
      rw [← Finset.mul_sum, hTelescoping (Nat.le_of_lt (hlt i))]
    rw [hSumEq, dist_eq_norm] at hDistBound
    exact hDistBound
  have hRightZero :
      Tendsto (fun i ↦ (1 / c) * (f (A.x (t i)) - f (A.x (l i)))) atTop (nhds 0) := by
    simpa using! Tendsto.const_mul (1 / c) hObjectiveGapZero
  exact squeeze_zero'
    (Eventually.of_forall fun i ↦ norm_nonneg _)
    hEventuallyLe
    hRightZero

/-- Chapter06 Theorem 6.1.10: suppose that the source-faithful Chapter 6 companion of Assumption
`(A₀)` holds; besides the base trust-region package, `f` is `C¹` on an open neighborhood
containing the closure of the initial lower level set. Then the gradient sequence of Algorithm
`6.1.1` converges to `0`, encoded as `Tendsto A.g atTop (nhds (0 : Point))`. -/
theorem tendsto_gradient_zero
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0Step6SourceFaithful A.toTrustRegionAlgorithm] :
    Tendsto A.g atTop (nhds (0 : Point)) := by
  -- Route correction: use the source subsequence contradiction directly on the current owner,
  -- combining the finite-success zero tail with the infinite-success large/small window bridge.
  by_contra hNot
  obtain ⟨ε0, hε0pos, t, htMono, htLarge⟩ :=
    A.extractLargeGradientSubsequence_of_not_tendsto_zero hNot
  by_cases hSuccessful : A.hasInfinitelyManySuccessfulIterations
  · let ε : ℝ := ε0 / 2
    have hεpos : 0 < ε := by
      dsimp [ε]
      linarith
    have hLargeHalf : ∀ i : ℕ, ε ≤ ‖A.g (t i)‖ := by
      intro i
      dsimp [ε]
      linarith [htLarge i]
    have hLargeSep : ∀ i : ℕ, 2 * ε ≤ ‖A.g (t i)‖ := by
      intro i
      dsimp [ε]
      linarith [htLarge i]
    have hFreqSmall :
        ∃ᶠ k : ℕ in atTop, A.gradientNormAt k < ε :=
      TrustRegionAlgorithm.frequently_smallGradient_of_hasInfinitelyManySuccessfulIterations_exactStop A
        hSuccessful hεpos
    obtain ⟨l, hlt, hlSmall, hWindow⟩ :=
      A.firstLaterSmallGradientIndex hLargeHalf hFreqSmall
    have hActive : ∀ k : ℕ, A.activeAt k :=
      A.activeAt_of_hasInfinitelyManySuccessfulIterations_exactStop
        A.epsilon_eq_zero A.gradient_stutter hSuccessful
    have hGapZero :
        Tendsto (fun i ↦ ‖A.x (t i) - A.x (l i)‖) atTop (nhds 0) :=
      TrustRegionAlgorithm.tendsto_iterateGap_zero_of_firstLaterSmallGradient A hActive hεpos
        htMono hlt hWindow
    let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
    have hxLevel :
        ∀ k : ℕ, A.x k ∈ lowerLevelSetOn Set.univ f A.x0 :=
      A.x_mem_lowerLevelSetOn_univ_of_allActive hActive
    obtain ⟨xBar, hxBar, φ, hφMono, hxt⟩ :=
      hA0.levelSet_bounded.isCompact_closure.tendsto_subseq
        (x := fun i ↦ A.x (t i))
        (fun i ↦ subset_closure (hxLevel (t i)))
    have hGapZero' :
        Tendsto (fun i ↦ ‖A.x (t (φ i)) - A.x (l (φ i))‖) atTop (nhds 0) :=
      hGapZero.comp hφMono.tendsto_atTop
    have hxl_sub :
        Tendsto (fun i ↦ A.x (l (φ i)) - A.x (t (φ i))) atTop (nhds (0 : Point)) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa [norm_sub_rev] using hGapZero'
    have hxl :
        Tendsto (fun i ↦ A.x (l (φ i))) atTop (nhds xBar) := by
      -- Add the vanishing iterate gap to the convergent `t`-subsequence to move the limit to `l`.
      simpa [sub_eq_add_neg, add_assoc] using hxl_sub.add hxt
    have hgt :
        Tendsto (fun i ↦ A.g (t (φ i))) atTop (nhds (gradient f xBar)) :=
      TrustRegionAlgorithm.gradientSubsequence_tendsto_gradientAtCluster A hxBar hxt
    have hgl :
        Tendsto (fun i ↦ A.g (l (φ i))) atTop (nhds (gradient f xBar)) :=
      TrustRegionAlgorithm.gradientSubsequence_tendsto_gradientAtCluster A hxBar hxl
    have hDiffZero :
        Tendsto (fun i ↦ A.g (t (φ i)) - A.g (l (φ i))) atTop (nhds (0 : Point)) := by
      simpa using hgt.sub hgl
    have hNormDiffZero :
        Tendsto (fun i ↦ ‖A.g (t (φ i)) - A.g (l (φ i))‖) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hDiffZero
    have hEventuallySmall :
        ∀ᶠ i : ℕ in atTop, ‖A.g (t (φ i)) - A.g (l (φ i))‖ < ε :=
      hNormDiffZero.eventually (Iio_mem_nhds hεpos)
    rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨I, hI⟩
    have hSep :
        ε ≤ ‖A.g (t (φ I)) - A.g (l (φ I))‖ := by
      exact TrustRegionAlgorithm.le_norm_sub_of_gradientNorm_separation
        (hLargeSep (φ I)) (hlSmall (φ I))
    exact not_lt_of_ge hSep (hI I le_rfl)
  · classical
    have hfinite : Set.Finite {k : ℕ | A.activeSuccessfulAt k} := by
      simpa [TrustRegionAlgorithm.hasInfinitelyManySuccessfulIterations] using hSuccessful
    obtain ⟨N, hZeroTail⟩ :=
      A.eventually_eq_zeroGradient_of_finiteActiveSuccessful
        A.epsilon_eq_zero A.gradient_stutter hfinite
    have hZeroAt : A.g (t N) = 0 := hZeroTail (t N) (htMono.id_le N)
    have hContr : ε0 ≤ 0 := by
      simpa [hZeroAt] using htLarge N
    exact (not_le_of_gt hε0pos) hContr

/-- Under the same source-faithful Chapter 6 companion of Assumption `(A₀)`, the gradient norms
also converge to `0`. -/
theorem tendsto_gradientNorm_zero
    {f : Point → ℝ} (A : TrustRegionAlgorithm.ExactFaithfulRun n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      f A.x0 A.subproblem A.s]
    [TrustRegionAlgorithm.TrustRegionAssumptionA0Step6SourceFaithful A.toTrustRegionAlgorithm] :
    Tendsto A.gradientNormAt atTop (nhds 0) := by
  -- Route correction: reduce the norm convergence corollary to the vector-valued theorem.
  have hNorm :
      Tendsto (fun k : ℕ ↦ ‖A.g k‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (TrustRegionAlgorithm.tendsto_gradient_zero A)
  change Tendsto (fun k : ℕ ↦ ‖A.g k‖) atTop (nhds 0)
  exact hNorm

end TrustRegionAlgorithm
