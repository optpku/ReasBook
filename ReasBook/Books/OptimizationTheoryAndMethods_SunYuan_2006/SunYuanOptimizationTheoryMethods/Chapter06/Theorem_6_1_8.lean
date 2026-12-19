/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_9.FaithfulRun
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1
import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7

noncomputable section

open Filter

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

namespace TrustRegionAlgorithm

/-- Helper for Chapter06 Theorem 6.1.8: a finite set of active-successful indices leaves a tail
with no active-successful iterations. -/
lemma existsSuccessFreeTailOfFiniteActiveSuccessful
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hfinite : Set.Finite {k : ℕ | A.activeSuccessfulAt k}) :
    ∃ N : ℕ, ∀ k ≥ N, ¬ A.activeSuccessfulAt k := by
  classical
  let s : Set ℕ := {k : ℕ | A.activeSuccessfulAt k}
  have hsFinite : s.Finite := by
    simpa [s] using hfinite
  by_cases hs : s.Nonempty
  · rcases Set.exists_max_image s id hsFinite hs with ⟨m, hm, hmax⟩
    refine ⟨m + 1, ?_⟩
    intro k hk hActiveSuccessful
    have hk_le : k ≤ m := hmax k (by simpa [s] using hActiveSuccessful)
    exact (Nat.not_succ_le_self m) (le_trans hk hk_le)
  · refine ⟨0, ?_⟩
    intro k _ hActiveSuccessful
    exact hs ⟨k, by simpa [s] using hActiveSuccessful⟩

/-- Helper for Chapter06 Theorem 6.1.8: on an exact-stop run, any tail iteration that is not
active-successful leaves the iterate unchanged. -/
lemma iterateSuccEq_of_notActiveSuccessful_exactStop
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.x (k + 1) = A.x k)
    {k : ℕ} (hk : ¬ A.activeSuccessfulAt k) :
    A.x (k + 1) = A.x k := by
  by_cases hActive : A.activeAt k
  · have hNotSuccessful : ¬ A.successfulAt k := fun hSuccessful ↦ hk ⟨hActive, hSuccessful⟩
    -- Active but unsuccessful iterations reject the trial step, so the iterate stays fixed.
    have hReject : ¬ A.η1 ≤ A.r k := by
      simpa [TrustRegionAlgorithm.successfulAt] using hNotSuccessful
    rw [A.iterate_update k hActive]
    simp [hReject]
  · -- Under exact stopping, every non-active iteration is already terminated.
    have hTerm : A.terminatedAt k := by
      rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.activeAt_iff, hε] at *
      exact le_of_not_gt hActive
    exact hStutter k hTerm

/-- Helper for Chapter06 Theorem 6.1.8: once active-successful iterations disappear, the iterate
tail is constant with anchor `A.x N`. -/
lemma iterateEqAnchorOfSuccessFreeTail
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.x (k + 1) = A.x k)
    {N : ℕ}
    (hTail : ∀ k ≥ N, ¬ A.activeSuccessfulAt k) :
    ∀ k ≥ N, A.x k = A.x N := by
  intro k hk
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hStep :
          A.x (N + m + 1) = A.x (N + m) := by
        exact A.iterateSuccEq_of_notActiveSuccessful_exactStop hε hStutter
          (hTail (N + m) (Nat.le_add_right N m))
      -- Collapse one more tail step and then reuse the induction hypothesis.
      calc
        A.x (N + (m + 1)) = A.x (N + m + 1) := by
          simp [Nat.add_assoc]
        _ = A.x (N + m) := hStep
        _ = A.x N := ih (Nat.le_add_right N m)

/-- Helper for Chapter06 Theorem 6.1.8: a success-free exact-stop tail forces the whole iterate
sequence to converge to its anchor point. -/
lemma tendstoConstOfSuccessFreeTail
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.x (k + 1) = A.x k)
    {N : ℕ}
    (hTail : ∀ k ≥ N, ¬ A.activeSuccessfulAt k) :
    Tendsto A atTop (nhds (A.x N)) := by
  -- The eventually constant tail reduces convergence to `tendsto_const_nhds`.
  have hEventuallyEq : (fun _ : ℕ ↦ A.x N) =ᶠ[atTop] A := by
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    symm
    exact A.iterateEqAnchorOfSuccessFreeTail hε hStutter hTail k hk
  exact Tendsto.congr' hEventuallyEq tendsto_const_nhds

/-- Helper for Chapter06 Theorem 6.1.8: on a success-free exact-stop tail, gradient uniqueness
forces every later recorded gradient to agree with the anchor gradient. -/
lemma gradientEqAnchorOfSuccessFreeTail
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.x (k + 1) = A.x k)
    {N : ℕ}
    (hTail : ∀ k ≥ N, ¬ A.activeSuccessfulAt k)
    {k : ℕ} (hk : N ≤ k) :
    A.g k = A.g N := by
  have hx : A.x k = A.x N := A.iterateEqAnchorOfSuccessFreeTail hε hStutter hTail k hk
  -- The tail iterate is the same point, so the gradient witness is unique there.
  have hGradAtK : HasGradientAt f (A.g k) (A.x N) := by
    simpa [hx] using A.hasGradientAt k
  exact hGradAtK.unique (A.hasGradientAt N)

/-- Helper for Chapter06 Theorem 6.1.8: on any tail of active unsuccessful iterations, the
trust-region radius decays at least geometrically with factor `γ₁`. -/
lemma radiusGeometricDecayOnSuccessFreeActiveTail
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {N : ℕ}
    (hTail : ∀ k ≥ N, A.activeAt k ∧ ¬ A.successfulAt k) :
    ∀ m : ℕ, A.Δ (N + m) ≤ A.γ1 ^ m * A.Δ N := by
  intro m
  induction m with
  | zero =>
      simp
  | succ m ih =>
      have hk : A.activeAt (N + m) ∧ ¬ A.successfulAt (N + m) :=
        hTail (N + m) (Nat.le_add_right N m)
      have hShrink : A.Δ (N + m + 1) ≤ A.γ1 * A.Δ (N + m) :=
        (A.radius_shrink (N + m) hk.1 (lt_of_not_ge hk.2)).2
      have hγ1_nonneg : 0 ≤ A.γ1 := le_of_lt A.gamma1_mem.1
      -- Apply the shrink estimate once and then the induction hypothesis.
      calc
        A.Δ (N + (m + 1)) = A.Δ (N + m + 1) := by
          simp [Nat.add_assoc]
        _ ≤ A.γ1 * A.Δ (N + m) := hShrink
        _ ≤ A.γ1 * (A.γ1 ^ m * A.Δ N) := by
          exact mul_le_mul_of_nonneg_left ih hγ1_nonneg
        _ = A.γ1 ^ (m + 1) * A.Δ N := by
          ring_nf

/-- Helper for Chapter06 Theorem 6.1.8: the geometric radius bound eventually drops below any
positive threshold. -/
lemma exists_smallRadiusOfGeometricDecay
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {N : ℕ}
    (hDecay : ∀ m : ℕ, A.Δ (N + m) ≤ A.γ1 ^ m * A.Δ N)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, A.Δ (N + m) < δ := by
  have hPow :
      Tendsto (fun m : ℕ ↦ A.γ1 ^ m * A.Δ N) atTop (nhds 0) := by
    have hPowLeft :
        Tendsto (fun m : ℕ ↦ A.Δ N * A.γ1 ^ m) atTop (nhds 0) := by
      simpa using Tendsto.const_mul (A.Δ N)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt A.gamma1_mem.1) A.gamma1_mem.2)
    simpa [mul_comm] using hPowLeft
  have hEventuallySmall :
      ∀ᶠ m : ℕ in atTop, A.γ1 ^ m * A.Δ N < δ :=
    hPow.eventually (Iio_mem_nhds hδ)
  rcases Filter.eventually_atTop.1 hEventuallySmall with ⟨M, hM⟩
  refine ⟨M, lt_of_le_of_lt (hDecay M) ?_⟩
  exact hM M le_rfl

end TrustRegionAlgorithm

/-- Chapter06 Theorem 6.1.8: under Assumption `(A₀)`, if the trust-region algorithm `A` has
only finitely many active successful iterations, uses exact stopping `A.ε = 0`, and stutters
after termination, then the iterate sequence converges to a first-order stationary point of `f`.
-/
theorem trustRegionAlgorithm_tendsto_stationary_of_finiteSuccessfulIterations
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAlgorithm.TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    (hfinite : Set.Finite {k : ℕ | A.activeSuccessfulAt k})
    (hε : A.ε = 0)
    (hStutter : ∀ k : ℕ, A.terminatedAt k → A.x (k + 1) = A.x k) :
    ∃ xStar : Point, Tendsto A atTop (nhds xStar) ∧ IsStationaryPoint f xStar := by
  rcases A.existsSuccessFreeTailOfFiniteActiveSuccessful hfinite with ⟨N, hTail⟩
  refine ⟨A.x N, ?_, ?_⟩
  · -- The success-free tail makes the iterate sequence eventually constant.
    exact A.tendstoConstOfSuccessFreeTail hε hStutter hTail
  · -- Route correction: prove stationarity directly from the success-free tail instead of using
    -- later Chapter 6 convergence results.
    rw [isStationaryPoint_iff]
    refine ⟨?_, (A.hasGradientAt N).differentiableAt⟩
    have hAnchorGradZero : A.g N = 0 := by
      by_contra hGradNe
      have hGradNormPos : 0 < ‖A.g N‖ := norm_pos_iff.mpr hGradNe
      have hTailGrad :
          ∀ k ≥ N, A.g k = A.g N := by
        intro k hk
        exact A.gradientEqAnchorOfSuccessFreeTail hε hStutter hTail hk
      have hTailActiveAndUnsuccessful :
          ∀ k ≥ N, A.activeAt k ∧ ¬ A.successfulAt k := by
        intro k hk
        have hActive : A.activeAt k := by
          rw [TrustRegionAlgorithm.activeAt_iff, hε, TrustRegionAlgorithm.gradientNormAt_eq,
            hTailGrad k hk]
          exact hGradNormPos
        have hNotSuccessful : ¬ A.successfulAt k := fun hSuccessful ↦ hTail k hk
          ⟨hActive, hSuccessful⟩
        exact ⟨hActive, hNotSuccessful⟩
      have hDecay :
          ∀ m : ℕ, A.Δ (N + m) ≤ A.γ1 ^ m * A.Δ N :=
        A.radiusGeometricDecayOnSuccessFreeActiveTail hTailActiveAndUnsuccessful
      obtain ⟨δ, hδ, hThreshold⟩ :=
        A.existsVerySuccessfulThreshold_of_gradientLowerBound hGradNormPos
      obtain ⟨m, hm⟩ := A.exists_smallRadiusOfGeometricDecay hDecay hδ
      let run : TrustRegionAlgorithm.FaithfulRun n f :=
        { toTrustRegionAlgorithm := A
          gradient_stutter := by
            intro k hk
            rw [← (A.hasGradientAt (k + 1)).gradient, ← (A.hasGradientAt k).gradient,
              hStutter k hk] }
      have hStage : A.textbookStageAt (N + m) :=
        run.textbookStageAt_of_activeAt (hTailActiveAndUnsuccessful _ (Nat.le_add_right N m)).1
      have hBound : ‖A.g N‖ ≤ A.gradientNormAt (N + m) := by
        rw [TrustRegionAlgorithm.gradientNormAt_eq, hTailGrad _ (Nat.le_add_right N m)]
      have hVerySuccessful : A.verySuccessfulAt (N + m) := (hThreshold _ hStage hBound hm).1
      exact (hTailActiveAndUnsuccessful (N + m) (Nat.le_add_right N m)).2
        (le_trans A.eta1_le_eta2 hVerySuccessful)
    -- The recorded zero anchor gradient matches the actual gradient of `f` at the anchor point.
    simpa [hAnchorGradZero] using (A.hasGradientAt N).gradient
