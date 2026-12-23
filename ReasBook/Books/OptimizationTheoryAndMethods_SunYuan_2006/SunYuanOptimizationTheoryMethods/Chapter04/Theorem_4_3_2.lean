/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1

noncomputable section

open Filter

section

variable {n : ℕ}

/-- The Crowder-Wolfe coefficient
`β_k = ⟪g_(k + 1), g_(k + 1) - g_k⟫ / ⟪d_k, g_(k + 1) - g_k⟫`. -/
def crowderWolfeBeta
    (gPrev gNext dPrev : ConjugateGradientPoint n) : ℝ :=
  dotProduct gNext (gNext - gPrev) / dotProduct dPrev (gNext - gPrev)

/-- The Crowder-Wolfe candidate direction before the restart test. -/
def crowderWolfeCandidateDirection
    (gPrev gNext dPrev : ConjugateGradientPoint n) : ConjugateGradientPoint n :=
  -gNext + crowderWolfeBeta gPrev gNext dPrev • dPrev

namespace ConjugateGradientRun

/-- A stationary accumulation point of a nonlinear conjugate-gradient run is an accumulation
point of the iterate sequence `method.x` together with the canonical stationary-point condition
for `f`. -/
structure StationaryAccumulationPoint
    (f : ConjugateGradientPoint n → ℝ)
    (method : ConjugateGradientRun (ConjugateGradientPoint n) f) where
  point : ConjugateGradientPoint n
  subsequence : ℕ → ℕ
  strictMono_subsequence : StrictMono subsequence
  tendsto_subsequence : Tendsto (method.x ∘ subsequence) atTop (nhds point)
  stationary : IsStationaryPoint f point

namespace StationaryAccumulationPoint

/-- The chosen subsequence converges to the stationary accumulation point along the canonical
iterate projection `method.x`. -/
theorem tendsto_iterates
    {f : ConjugateGradientPoint n → ℝ}
    {method : ConjugateGradientRun (ConjugateGradientPoint n) f}
    (h : StationaryAccumulationPoint f method) :
    Tendsto (method.x ∘ h.subsequence) atTop (nhds h.point) :=
  h.tendsto_subsequence

/-- The stationary limit point of a nonlinear conjugate-gradient run has vanishing gradient. -/
theorem gradient_eq_zero
    {f : ConjugateGradientPoint n → ℝ}
    {method : ConjugateGradientRun (ConjugateGradientPoint n) f}
    (h : StationaryAccumulationPoint f method) :
    gradient f h.point = 0 :=
  h.stationary.gradient_eq_zero

/-- A bundled stationary accumulation point is equivalent to an explicit stationary-limit
subsequence witness on the canonical iterate sequence `method.x`. -/
theorem exists_iff
    {f : ConjugateGradientPoint n → ℝ}
    {method : ConjugateGradientRun (ConjugateGradientPoint n) f} :
    Nonempty (StationaryAccumulationPoint f method) ↔
      ∃ point : ConjugateGradientPoint n, ∃ subsequence : ℕ → ℕ,
        StrictMono subsequence ∧
          Tendsto (method.x ∘ subsequence) atTop (nhds point) ∧
            IsStationaryPoint f point := by
  constructor
  · rintro ⟨accumulationPoint⟩
    exact ⟨accumulationPoint.point, accumulationPoint.subsequence,
      accumulationPoint.strictMono_subsequence, accumulationPoint.tendsto_subsequence,
      accumulationPoint.stationary⟩
  · rintro ⟨point, subsequence, hStrictMono, hTendsto, hStationary⟩
    exact ⟨⟨point, subsequence, hStrictMono, hTendsto, hStationary⟩⟩

end StationaryAccumulationPoint

/-- A nonlinear conjugate-gradient run is a Crowder-Wolfe run with exact line search and restart
strategy when it starts in the steepest-descent direction, every nonstationary step performs
exact line search and the textbook iterate update, the Hestenes-Stiefel/Crowder-Wolfe
denominator is nonzero away from restart indices, the next direction either restarts at
indices divisible by `n` or by the ascent test, or else follows the Crowder-Wolfe update, and
once a zero gradient is reached the infinite-sequence encoding stays fixed. This packages the
actual source object without the extra tolerance parameter from `Algorithm_4_2_2`. -/
structure CrowderWolfe
    (f : ConjugateGradientPoint n → ℝ)
    (method : ConjugateGradientRun (ConjugateGradientPoint n) f) : Prop where
  stationaryContinuation : method.HasStationaryContinuation
  direction_zero : method.d 0 = -method.g 0
  exactLineSearch :
    ∀ k : ℕ, method.g k ≠ 0 →
      IsExactLineSearchStepOnNonnegativeRay f (method.x k) (method.d k) (method.α k)
  iterate_eq :
    ∀ k : ℕ, method.g k ≠ 0 →
      method.x (k + 1) = method.x k + method.α k • method.d k
  betaDenominatorNonzero :
    ∀ k : ℕ, method.g k ≠ 0 → method.g (k + 1) ≠ 0 → ¬ n ∣ (k + 1) →
      dotProduct (method.d k) (method.g (k + 1) - method.g k) ≠ 0
  restartAtPeriod :
    ∀ k : ℕ, method.g k ≠ 0 → method.g (k + 1) ≠ 0 → n ∣ (k + 1) →
      method.d (k + 1) = -method.g (k + 1)
  restartAtAscent :
    ∀ k : ℕ, method.g k ≠ 0 → method.g (k + 1) ≠ 0 → ¬ n ∣ (k + 1) →
      0 <
        dotProduct
          (crowderWolfeCandidateDirection (method.g k) (method.g (k + 1)) (method.d k))
          (method.g (k + 1)) →
      method.d (k + 1) = -method.g (k + 1)
  continueStep :
    ∀ k : ℕ, method.g k ≠ 0 → method.g (k + 1) ≠ 0 → ¬ n ∣ (k + 1) →
      dotProduct
          (crowderWolfeCandidateDirection (method.g k) (method.g (k + 1)) (method.d k))
          (method.g (k + 1)) ≤
        0 →
      method.d (k + 1) =
        crowderWolfeCandidateDirection (method.g k) (method.g (k + 1)) (method.d k)

end ConjugateGradientRun

variable (f : ConjugateGradientPoint n → ℝ)
variable (method : ConjugateGradientRun (ConjugateGradientPoint n) f)

namespace ConjugateGradientRun.CrowderWolfe

/-- Helper for Chapter04 Theorem 4.3.2: a pointwise `C¹` witness makes the gradient field
continuous at that point. -/
theorem continuousAt_gradient_of_contDiffAt
    {x : ConjugateGradientPoint n}
    (hC1 : ContDiffAt ℝ 1 f x) :
    ContinuousAt (gradient f) x := by
  -- Reexpress the gradient through the continuous Riesz isomorphism applied to `fderiv`.
  have hfderivContDiffAt : ContDiffAt ℝ 0 (fderiv ℝ f) x :=
    hC1.fderiv_right (m := 0) (by norm_num)
  have hGradContDiffAt :
      ContDiffAt ℝ 0
        (((InnerProductSpace.toDual ℝ (ConjugateGradientPoint n)).symm) ∘
          (fderiv ℝ f)) x := by
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ (ConjugateGradientPoint n)).symm)).contDiffAt.comp x
          hfderivContDiffAt
  change ContinuousAt
    (((InnerProductSpace.toDual ℝ (ConjugateGradientPoint n)).symm) ∘
      (fderiv ℝ f)) x
  exact hGradContDiffAt.continuousAt

/-- Helper for Chapter04 Theorem 4.3.2: exact line search and stationary continuation keep every
Crowder-Wolfe iterate in the initial lower level set. -/
theorem x_mem_lowerLevelSetOn_univ
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 := by
  induction k with
  | zero =>
      -- The initial iterate belongs to its own lower level set.
      simp [lowerLevelSetOn, method.x_zero]
  | succ k ih =>
      by_cases hk : method.g k = 0
      · -- After a zero gradient, stationary continuation freezes the iterate sequence.
        have hEq : method.x (k + 1) = method.x k :=
          hCrowderWolfe.stationaryContinuation k hk
        simpa [hEq] using ih
      · -- On a nonstationary step, exact line search cannot raise the objective above its
        -- value at the base point of the ray.
        have hfxk : f (method.x k) ≤ f method.x0 := by
          exact ((mem_lowerLevelSetOn Set.univ f method.x0 (method.x k)).1 ih).2
        have hmin :
            LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
              LineSearch.profile f (method.x k) (method.d k) 0 :=
          (hCrowderWolfe.exactLineSearch k hk).optimal (by simp)
        have hfxsucc : f (method.x (k + 1)) ≤ f (method.x k) := by
          simpa [LineSearch.profile_apply, LineSearch.profile_zero,
            hCrowderWolfe.iterate_eq k hk] using hmin
        exact (mem_lowerLevelSetOn Set.univ f method.x0 (method.x (k + 1))).2
          ⟨by simp, le_trans hfxsucc hfxk⟩

/-- Helper for Chapter04 Theorem 4.3.2: a descent direction accepted by exact line search must
use a strictly positive steplength. -/
theorem stepSize_pos
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    {k : ℕ} (hk : method.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (method.x k) (method.d k)) :
    0 < method.α k := by
  -- Compare the accepted step with a small ray step produced by local decrease.
  rcases hDescent.exists_localDecrease_lineSearchObjective with ⟨δ, hδpos, hDecrease⟩
  by_contra hAlphaNonpos
  have hAlphaEqZero : method.α k = 0 := by
    linarith [(hCrowderWolfe.exactLineSearch k hk).nonneg]
  have hHalfNonneg : 0 ≤ δ / 2 := by positivity
  have hExactAtHalf :
      LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
        LineSearch.profile f (method.x k) (method.d k) (δ / 2) :=
    (hCrowderWolfe.exactLineSearch k hk).optimal hHalfNonneg
  have hStrictAtHalf :
      LineSearch.profile f (method.x k) (method.d k) (δ / 2) <
        LineSearch.profile f (method.x k) (method.d k) 0 := by
    refine hDecrease (δ / 2) ?_ ?_
    · positivity
    · linarith
  rw [hAlphaEqZero] at hExactAtHalf
  linarith

/-- Helper for Chapter04 Theorem 4.3.2: once the current search direction is descent, exact line
search makes the next gradient orthogonal to that direction. -/
theorem inner_nextGradient_direction_eq_zero
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    {k : ℕ} (hk : method.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (method.x k) (method.d k)) :
    inner ℝ (method.g (k + 1)) (method.d k) = 0 := by
  -- The accepted step is interior to the nonnegative ray, so the line-search derivative vanishes.
  have hAlphaPos : 0 < method.α k :=
    ConjugateGradientRun.CrowderWolfe.stepSize_pos
      (f := f) (method := method) hCrowderWolfe hk hDescent
  have hDerivZero :
      deriv (LineSearch.profile f (method.x k) (method.d k)) (method.α k) = 0 := by
    have hNhds : Set.Ici 0 ∈ nhds (method.α k) :=
      Ici_mem_nhds hAlphaPos
    exact (hCrowderWolfe.exactLineSearch k hk).isMinOn.isLocalMin hNhds |>.deriv_eq_zero
  have hGradAtAccepted :
      HasGradientAt f (method.g (k + 1))
        (method.x k + method.α k • method.d k) := by
    simpa [hCrowderWolfe.iterate_eq k hk] using method.hasGradientAt (k + 1)
  have hDerivAccepted :
      deriv (LineSearch.profile f (method.x k) (method.d k)) (method.α k) =
        inner ℝ (method.g (k + 1)) (method.d k) := by
    simpa using
      hGradAtAccepted.deriv_lineSearchObjective_apply
        (x := method.x k) (d := method.d k) (t := method.α k)
  simpa [hDerivZero] using hDerivAccepted.symm

/-- Helper for Chapter04 Theorem 4.3.2: every nonstationary Crowder-Wolfe search direction
retains the normalized descent identity `⟪g_k, d_k⟫ = -‖g_k‖²`. -/
theorem inner_gradient_direction_eq_neg_sq
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method) :
    ∀ k : ℕ, method.g k ≠ 0 →
      inner ℝ (method.g k) (method.d k) = -‖method.g k‖ ^ (2 : ℕ) := by
  intro k
  induction k with
  | zero =>
      intro hk
      -- The initial direction is steepest descent.
      rw [hCrowderWolfe.direction_zero]
      simp [inner_neg_right]
  | succ k ih =>
      intro hkNext
      have hk : method.g k ≠ 0 := by
        intro hkZero
        have hkNextZero :
            method.g (k + 1) = 0 :=
          method.g_eq_zero_of_gradient_eq_zero
            hCrowderWolfe.stationaryContinuation hkZero (Nat.le_succ k)
        exact hkNext hkNextZero
      have hInnerPrev :
          inner ℝ (method.g k) (method.d k) = -‖method.g k‖ ^ (2 : ℕ) :=
        ih hk
      have hDescentPrev : IsDescentDirectionAt f (method.x k) (method.d k) := by
        rw [IsDescentDirectionAt, method.gradient_eq k, hInnerPrev]
        have hNormSqPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
        linarith
      have hOrthPrev :
          inner ℝ (method.g (k + 1)) (method.d k) = 0 :=
        ConjugateGradientRun.CrowderWolfe.inner_nextGradient_direction_eq_zero
          (f := f) (method := method) hCrowderWolfe hk hDescentPrev
      by_cases hPeriod : n ∣ (k + 1)
      · -- Periodic restart resets the next direction to steepest descent.
        rw [hCrowderWolfe.restartAtPeriod k hk hkNext hPeriod]
        simp [inner_neg_right]
      · by_cases hAscent :
            0 <
              dotProduct
                (crowderWolfeCandidateDirection
                  (method.g k) (method.g (k + 1)) (method.d k))
                (method.g (k + 1))
        · -- The ascent-test restart also resets the next direction to steepest descent.
          rw [hCrowderWolfe.restartAtAscent k hk hkNext hPeriod hAscent]
          simp [inner_neg_right]
        · -- In the continuation branch, the exact-line-search orthogonality kills the carry term.
          rw [hCrowderWolfe.continueStep k hk hkNext hPeriod (le_of_not_gt hAscent)]
          calc
            inner ℝ (method.g (k + 1))
                (crowderWolfeCandidateDirection
                  (method.g k) (method.g (k + 1)) (method.d k)) =
                inner ℝ (method.g (k + 1)) (-method.g (k + 1)) +
                  inner ℝ (method.g (k + 1))
                    (crowderWolfeBeta
                      (method.g k) (method.g (k + 1)) (method.d k) •
                      method.d k) := by
              simp [crowderWolfeCandidateDirection, inner_add_right]
            _ = -‖method.g (k + 1)‖ ^ (2 : ℕ) +
                crowderWolfeBeta (method.g k) (method.g (k + 1)) (method.d k) *
                  inner ℝ (method.g (k + 1)) (method.d k) := by
              simp [inner_neg_right, inner_smul_right]
            _ = -‖method.g (k + 1)‖ ^ (2 : ℕ) := by
              simp [hOrthPrev]

/-- Helper for Chapter04 Theorem 4.3.2: every restart stage uses the steepest-descent direction
`-g_k`. -/
theorem restartDirection_eq_negGradient
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    {k : ℕ} (hRestart : k = 0 ∨ n ∣ k) :
    method.d k = -method.g k := by
  -- Split the restart arithmetic once so later proofs can work directly with the steepest
  -- descent direction at restart stages.
  rcases hRestart with rfl | hRestart
  · exact hCrowderWolfe.direction_zero
  · cases k with
    | zero =>
        exact hCrowderWolfe.direction_zero
    | succ k =>
        simpa [Nat.succ_eq_add_one] using
          hCrowderWolfe.restartAtPeriod k (hNoZero k) (hNoZero (k + 1)) hRestart

/-- Helper for Chapter04 Theorem 4.3.2: continuity on the closure of the initial lower level set
forces the closure to remain inside that lower level set. -/
theorem mem_lowerLevelSetOn_of_mem_closure
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {x : ConjugateGradientPoint n}
    (hx : x ∈ closure (lowerLevelSetOn Set.univ f method.x0)) :
    x ∈ lowerLevelSetOn Set.univ f method.x0 := by
  -- Continuity at a closure point rules out the objective jumping above the anchored level.
  rw [mem_lowerLevelSetOn]
  refine ⟨by simp, ?_⟩
  by_contra hxNotLe
  have hxGt : f method.x0 < f x := lt_of_not_ge hxNotLe
  have hUpperNhds :
      f ⁻¹' Set.Ioi (f method.x0) ∈ nhds x :=
    (hC1 x hx).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hxGt)
  rcases (mem_closure_iff_nhds.1 hx) _ hUpperNhds with ⟨y, hyUpper, hyLevel⟩
  exact
    not_lt_of_ge
      ((mem_lowerLevelSetOn Set.univ f method.x0 y).1 hyLevel).2
      (by simpa using hyUpper)

/-- Helper for Chapter04 Theorem 4.3.2: a pointwise `C¹` witness at the base point and at one
fixed negative-gradient trial point makes that trial-gap map continuous at the base point. -/
theorem continuousAt_negGradientTrialGap_of_contDiffAt
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {x : ConjugateGradientPoint n} {τ : ℝ}
    (hx : x ∈ closure (lowerLevelSetOn Set.univ f method.x0))
    (hTrial :
      x + τ • (-gradient f x) ∈ closure (lowerLevelSetOn Set.univ f method.x0)) :
    ContinuousAt
      (fun y : ConjugateGradientPoint n ↦ f (y + τ • (-gradient f y)) - f y) x := by
  -- The fixed trial-gap map is the difference of the base objective and the objective pulled back
  -- through the continuous negative-gradient step map.
  have hGradCont :
      ContinuousAt (gradient f) x :=
    continuousAt_gradient_of_contDiffAt (f := f) (hC1 x hx)
  have hStepCont :
      ContinuousAt (fun y : ConjugateGradientPoint n ↦ y + τ • (-gradient f y)) x := by
    exact continuousAt_id.add ((hGradCont.neg).const_smul τ)
  have hTrialCont : ContinuousAt f (x + τ • (-gradient f x)) :=
    (hC1 _ hTrial).continuousAt
  have hPullback :
      ContinuousAt (fun y : ConjugateGradientPoint n ↦ f (y + τ • (-gradient f y))) x :=
    ContinuousAt.comp hTrialCont hStepCont
  exact hPullback.sub (hC1 x hx).continuousAt

/-- Helper for Chapter04 Theorem 4.3.2: if the gradient norm at a closure point is already
smaller than `ε`, then all sufficiently nearby points also have gradient norm smaller than
`ε`. -/
theorem exists_ball_gradientNorm_lt_of_lt
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {x : ConjugateGradientPoint n} {ε : ℝ}
    (hx : x ∈ closure (lowerLevelSetOn Set.univ f method.x0))
    (hxLt : ‖gradient f x‖ < ε) :
    ∃ ρ > 0, ∀ y : ConjugateGradientPoint n, y ∈ Metric.ball x ρ →
      ‖gradient f y‖ < ε := by
  -- Continuity of the gradient norm turns the strict bound at `x` into a whole metric
  -- neighborhood of strict bounds.
  have hNormCont :
      ContinuousAt (fun y : ConjugateGradientPoint n ↦ ‖gradient f y‖) x :=
    (continuousAt_gradient_of_contDiffAt (f := f) (hC1 x hx)).norm
  have hSmallNhds :
      (fun y : ConjugateGradientPoint n ↦ ‖gradient f y‖) ⁻¹' Set.Iio ε ∈ nhds x :=
    hNormCont.preimage_mem_nhds (Iio_mem_nhds hxLt)
  rcases Metric.mem_nhds_iff.1 hSmallNhds with ⟨ρ, hρPos, hρSubset⟩
  exact ⟨ρ, hρPos, fun y hy ↦ by simpa using hρSubset hy⟩

/-- Helper for Chapter04 Theorem 4.3.2: every closure point with gradient norm at least `ε`
admits one fixed negative-gradient trial step that decreases the objective uniformly on a whole
metric neighborhood of that point. -/
theorem exists_ball_trialDecrease_of_gradient_lowerBound
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {x : ConjugateGradientPoint n} {ε : ℝ}
    (hε : 0 < ε)
    (hx : x ∈ closure (lowerLevelSetOn Set.univ f method.x0))
    (hxGe : ε ≤ ‖gradient f x‖) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ η : ℝ, 0 < η ∧
      ∀ y : ConjugateGradientPoint n, y ∈ Metric.ball x ρ →
        f (y + τ • (-gradient f y)) ≤ f y - η := by
  have hxLevel :
      x ∈ lowerLevelSetOn Set.univ f method.x0 :=
    mem_lowerLevelSetOn_of_mem_closure (f := f) (method := method) hC1 hx
  have hxGradNe : gradient f x ≠ 0 := by
    intro hxZero
    have hNormZero : ‖gradient f x‖ = 0 := by simp [hxZero]
    rw [hNormZero] at hxGe
    linarith
  have hDescent : IsDescentDirectionAt f x (-gradient f x) := by
    -- A nonzero gradient makes the restart direction a genuine descent direction.
    rw [IsDescentDirectionAt]
    have hNormSqPos : 0 < ‖gradient f x‖ ^ (2 : ℕ) := by positivity
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨δ, hδPos, hDecrease⟩ := hDescent.exists_localDecrease_lineSearchObjective
  let τ : ℝ := δ / 2
  have hτPos : 0 < τ := by
    dsimp [τ]
    linarith
  have hτLt : τ < δ := by
    dsimp [τ]
    linarith
  have hTrialDrop :
      f (x + τ • (-gradient f x)) < f x := by
    -- The pointwise descent estimate at `x` gives one strictly improving trial step.
    simpa [τ, LineSearch.profile_apply, LineSearch.profile_zero] using
      hDecrease τ hτPos hτLt
  have hxObjLe : f x ≤ f method.x0 :=
    ((mem_lowerLevelSetOn Set.univ f method.x0 x).1 hxLevel).2
  have hTrialMem :
      x + τ • (-gradient f x) ∈ closure (lowerLevelSetOn Set.univ f method.x0) := by
    refine subset_closure ?_
    rw [mem_lowerLevelSetOn]
    refine ⟨by simp, ?_⟩
    exact le_trans (le_of_lt hTrialDrop) hxObjLe
  let gap : ConjugateGradientPoint n → ℝ :=
    fun y ↦ f (y + τ • (-gradient f y)) - f y
  have hGapCont :
      ContinuousAt gap x :=
    continuousAt_negGradientTrialGap_of_contDiffAt
      (f := f) (method := method) hC1 hx hTrialMem
  have hGapNeg : gap x < 0 := by
    dsimp [gap]
    linarith
  let η : ℝ := -gap x / 2
  have hηPos : 0 < η := by
    dsimp [η]
    linarith
  have hGapNhds :
      {y : ConjugateGradientPoint n | gap y < -η} ∈ nhds x := by
    have hConst : ContinuousAt (fun _ : ConjugateGradientPoint n ↦ (-η : ℝ)) x :=
      continuous_const.continuousAt
    have hPoint : gap x < -η := by
      dsimp [η]
      linarith
    exact hGapCont.eventually_lt hConst hPoint
  rcases Metric.mem_nhds_iff.1 hGapNhds with ⟨ρ, hρPos, hρSubset⟩
  refine ⟨ρ, hρPos, τ, hτPos, η, hηPos, ?_⟩
  intro y hy
  have hyGap : gap y < -η := hρSubset hy
  dsimp [gap] at hyGap ⊢
  linarith

/-- Helper for Chapter04 Theorem 4.3.2: a zero recorded gradient yields a stationary
accumulation point by following the constant tail enforced by stationary continuation. -/
theorem exists_stationaryAccumulationPoint_of_gradient_eq_zero
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    {k : ℕ} (hk : method.g k = 0) :
    ∃ point : ConjugateGradientPoint n, ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
        Tendsto (method.x ∘ subsequence) atTop (nhds point) ∧
        IsStationaryPoint f point := by
  refine ⟨method.x k, fun i ↦ k + i, ?_, ?_, ?_⟩
  · -- The shifted index map is a genuine subsequence.
    intro i j hij
    simpa [Nat.add_comm] using add_lt_add_right hij k
  · -- Stationary continuation turns the shifted iterate sequence into a constant tail.
    have hEventuallyEq :
        (fun _ : ℕ ↦ method.x k) =ᶠ[atTop] (method.x ∘ fun i ↦ k + i) := by
      refine Filter.Eventually.of_forall ?_
      intro i
      simp [Function.comp_apply,
        method.x_eq_of_gradient_eq_zero
          hCrowderWolfe.stationaryContinuation hk (Nat.le_add_right k i)]
    exact Tendsto.congr' hEventuallyEq tendsto_const_nhds
  · -- The zero-gradient iterate is stationary in the Chapter 1 sense.
    exact method.isStationaryPoint_of_gradient_eq_zero hk

/-- Helper for Chapter04 Theorem 4.3.2: boundedness of the initial lower level set gives a
convergent subsequence of Crowder-Wolfe iterates. -/
theorem exists_convergentSubsequence
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0)) :
    ∃ point : ConjugateGradientPoint n, ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
        Tendsto (method.x ∘ subsequence) atTop (nhds point) := by
  have hCompact :
      IsCompact (closure (lowerLevelSetOn Set.univ f method.x0)) :=
    hLevelSetBounded.isCompact_closure
  have hMemClosure :
      ∀ k : ℕ, method.x k ∈ closure (lowerLevelSetOn Set.univ f method.x0) := by
    intro k
    exact subset_closure <|
      ConjugateGradientRun.CrowderWolfe.x_mem_lowerLevelSetOn_univ
        (f := f) (method := method) hCrowderWolfe k
  -- Extract the convergent subsequence directly from compactness of the closure.
  rcases hCompact.tendsto_subseq hMemClosure with ⟨point, _, subsequence, hStrictMono, hTendsto⟩
  exact ⟨point, subsequence, hStrictMono, hTendsto⟩

/-- Helper for Chapter04 Theorem 4.3.2: if the full gradient sequence tends to `0`, then any
accumulation point of the iterate sequence is stationary. -/
theorem isStationaryPoint_of_accumulationPoint_of_gradientTendstoZero
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {point : ConjugateGradientPoint n} {subsequence : ℕ → ℕ}
    (hStrictMono : StrictMono subsequence)
    (hTendsto : Tendsto (method.x ∘ subsequence) atTop (nhds point))
    (hGradTendsto : Tendsto (fun k : ℕ ↦ gradient f (method.x k)) atTop (nhds 0)) :
    IsStationaryPoint f point := by
  have hPointMem :
      point ∈ closure (lowerLevelSetOn Set.univ f method.x0) := by
    -- The subsequential limit lies in the closure because every subsequence term stays in the
    -- bounded lower level set.
    have hClosed :
        IsClosed (closure (lowerLevelSetOn Set.univ f method.x0)) :=
      isClosed_closure
    refine hClosed.mem_of_tendsto hTendsto ?_
    refine Filter.Eventually.of_forall ?_
    intro i
    exact subset_closure
      (ConjugateGradientRun.CrowderWolfe.x_mem_lowerLevelSetOn_univ
        (f := f) (method := method) hCrowderWolfe (subsequence i))
  have hGradContinuousAt : ContinuousAt (gradient f) point :=
    continuousAt_gradient_of_contDiffAt (f := f) (hC1 point hPointMem)
  have hGradSubseq :
      Tendsto (fun k : ℕ ↦ gradient f (method.x (subsequence k))) atTop (nhds 0) :=
    hGradTendsto.comp hStrictMono.tendsto_atTop
  have hGradAtPoint :
      Tendsto (fun k : ℕ ↦ gradient f (method.x (subsequence k))) atTop
        (nhds (gradient f point)) := by
    -- Continuity transports the subsequential iterate convergence through the gradient map.
    exact hGradContinuousAt.tendsto.comp hTendsto
  rw [isStationaryPoint_iff]
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique hGradAtPoint hGradSubseq
  · exact (hC1 point hPointMem).differentiableAt_one

/-- Helper for Chapter04 Theorem 4.3.2: every nonstationary Crowder-Wolfe step is
objective-nonincreasing. -/
theorem objectiveStep_nonincrease
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    {k : ℕ} (hk : method.g k ≠ 0) :
    f (method.x (k + 1)) ≤ f (method.x k) := by
  -- Compare the accepted exact-line-search step with the zero trial step on the same ray.
  have hOptimal :
      LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
        LineSearch.profile f (method.x k) (method.d k) 0 :=
    (hCrowderWolfe.exactLineSearch k hk).optimal (by simp)
  simpa [LineSearch.profile_apply, LineSearch.profile_zero,
    hCrowderWolfe.iterate_eq k hk] using hOptimal

/-- Helper for Chapter04 Theorem 4.3.2: boundedness of the initial lower level set makes the
objective values on that level set bounded below. -/
theorem objective_bddBelow_image_lowerLevelSet
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x) :
    BddBelow (f '' lowerLevelSetOn Set.univ f method.x0) := by
  have hCompact :
      IsCompact (closure (lowerLevelSetOn Set.univ f method.x0)) :=
    hLevelSetBounded.isCompact_closure
  have hContOnClosure :
      ContinuousOn f (closure (lowerLevelSetOn Set.univ f method.x0)) := by
    intro x hx
    exact (hC1 x hx).continuousAt.continuousWithinAt
  have hImageBddBelow :
      BddBelow (f '' closure (lowerLevelSetOn Set.univ f method.x0)) :=
    hCompact.bddBelow_image hContOnClosure
  -- Restrict the compact-closure bound back to the actual lower level set image.
  refine hImageBddBelow.mono ?_
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, subset_closure hx, rfl⟩

/-- Helper for Chapter04 Theorem 4.3.2: if no zero gradient iterate occurs, the one-step
objective drops `f (x_k) - f (x_{k+1})` converge to `0`. -/
theorem objectiveGap_tendstoZero_of_noZero
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x) :
    Tendsto (fun k : ℕ ↦ f (method.x k) - f (method.x (k + 1))) atTop (nhds 0) := by
  have hAntitone : Antitone (fun k : ℕ ↦ f (method.x k)) := by
    intro a b hab
    induction hab with
    | refl =>
        rfl
    | @step b hab ih =>
        exact le_trans
          (ConjugateGradientRun.CrowderWolfe.objectiveStep_nonincrease
            (f := f) (method := method) hCrowderWolfe (hNoZero b))
          ih
  have hRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (method.x k)) := by
    have hImageBddBelow :
        BddBelow (f '' lowerLevelSetOn Set.univ f method.x0) :=
      ConjugateGradientRun.CrowderWolfe.objective_bddBelow_image_lowerLevelSet
        (f := f) (method := method) hLevelSetBounded hC1
    -- Every iterate stays in the canonical lower level set, so its objective belongs to that
    -- bounded-below image.
    refine hImageBddBelow.mono ?_
    rintro y ⟨k, rfl⟩
    exact ⟨method.x k,
      ConjugateGradientRun.CrowderWolfe.x_mem_lowerLevelSetOn_univ
        (f := f) (method := method) hCrowderWolfe k,
      rfl⟩
  rcases tendsto_atTop_of_antitone hAntitone with hObjAtBot | ⟨l, hObjTendsto⟩
  · rcases hRangeBddBelow with ⟨m, hm⟩
    rw [tendsto_atTop_atBot] at hObjAtBot
    rcases hObjAtBot (m - 1) with ⟨N, hN⟩
    have hmN : m ≤ f (method.x N) := hm ⟨N, rfl⟩
    have hleN : f (method.x N) ≤ m - 1 := hN N le_rfl
    linarith
  · have hObjShift :
        Tendsto (fun k : ℕ ↦ f (method.x (k + 1))) atTop (nhds l) := by
      convert hObjTendsto.comp (tendsto_add_atTop_nat 1) using 1
      funext k
      rfl
    -- Consecutive objective values share the same limit, so their difference tends to `0`.
    simpa [sub_eq_add_neg] using hObjTendsto.sub hObjShift

/-- Helper for Chapter04 Theorem 4.3.2: a uniform exact-line-search drop on periodic restart
stages turns a fixed positive gradient lower bound into a fixed positive objective gap. -/
theorem restartStep_uniformObjectiveDrop
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    (_hGradLipschitz :
      ∃ L : NNReal,
        LipschitzOnWith L (gradient f) (lowerLevelSetOn Set.univ f method.x0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ k : ℕ, (k = 0 ∨ n ∣ k) →
      ε ≤ ‖gradient f (method.x k)‖ →
      c ≤ f (method.x k) - f (method.x (k + 1)) := by
  classical
  let LevelSet := lowerLevelSetOn Set.univ f method.x0
  let Kε : Set (ConjugateGradientPoint n) :=
    closure LevelSet ∩ {x : ConjugateGradientPoint n | ε ≤ ‖gradient f x‖}
  have hKεClosed : IsClosed Kε := by
    -- Route correction: instead of rebuilding the Chapter 2 short-ray barrier globally, isolate
    -- the compact set of level-set closure points whose gradient norm is at least `ε`.
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxClosure : x ∈ closure LevelSet
    · have hxLt : ‖gradient f x‖ < ε := by
        have hxNotGe : ¬ ε ≤ ‖gradient f x‖ := by
          intro hxGe
          exact hx ⟨hxClosure, hxGe⟩
        exact lt_of_not_ge hxNotGe
      rcases
          exists_ball_gradientNorm_lt_of_lt
            (f := f) (method := method) hC1 hxClosure hxLt with
        ⟨ρ, hρPos, hρSmall⟩
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x hρPos) ?_
      intro y hy
      show y ∈ Kεᶜ
      intro hyKε
      exact not_lt_of_ge hyKε.2 (hρSmall y hy)
    · refine Filter.mem_of_superset
        (isClosed_closure.isOpen_compl.mem_nhds hxClosure) ?_
      intro y hy
      show y ∈ Kεᶜ
      intro hyKε
      exact hy hyKε.1
  have hCompact :
      IsCompact (closure LevelSet) :=
    hLevelSetBounded.isCompact_closure
  have hKεCompact : IsCompact Kε :=
    hCompact.of_isClosed_subset hKεClosed (fun x hx ↦ hx.1)
  have hEach :
      ∀ z : Kε, ∃ ρ : ℝ, 0 < ρ ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ η : ℝ, 0 < η ∧
        ∀ y : ConjugateGradientPoint n, y ∈ Metric.ball (z : ConjugateGradientPoint n) ρ →
          f (y + τ • (-gradient f y)) ≤ f y - η := by
    intro z
    exact
      exists_ball_trialDecrease_of_gradient_lowerBound
        (f := f) (method := method) hC1 hε z.2.1 z.2.2
  choose ρ hρPos τ hτPos η hηPos hTrialDecrease using hEach
  obtain ⟨t, htcover⟩ :=
    hKεCompact.elim_finite_subcover
      (fun z : Kε ↦ Metric.ball (z : ConjugateGradientPoint n) (ρ z))
      (fun _ ↦ Metric.isOpen_ball) <| by
        intro x hx
        refine Set.mem_iUnion.2 ?_
        refine ⟨⟨x, hx⟩, ?_⟩
        simpa [Metric.mem_ball] using hρPos ⟨x, hx⟩
  let vals : Finset ℝ := insert 1 (t.image η)
  have hValsNonempty : vals.Nonempty := by
    simp [vals]
  let c : ℝ := vals.min' hValsNonempty
  refine ⟨c, ?_, ?_⟩
  · -- The compact cover contributes finitely many positive local drop constants, so their
    -- minimum is still positive.
    have hcMem : c ∈ vals := Finset.min'_mem vals hValsNonempty
    rcases Finset.mem_insert.mp hcMem with hcOne | hcImage
    · rw [hcOne]
      norm_num
    · rcases Finset.mem_image.mp hcImage with ⟨z, hz, hEq⟩
      rw [← hEq]
      exact hηPos z
  · intro k hRestart hGradLower
    have hxkLevel : method.x k ∈ LevelSet :=
      ConjugateGradientRun.CrowderWolfe.x_mem_lowerLevelSetOn_univ
        (f := f) (method := method) hCrowderWolfe k
    have hxkKε : method.x k ∈ Kε := by
      refine ⟨subset_closure hxkLevel, hGradLower⟩
    have hxkCover :
        method.x k ∈ ⋃ z : Kε, ⋃ _ : z ∈ t, Metric.ball (z : ConjugateGradientPoint n) (ρ z) := by
      simpa using htcover hxkKε
    rcases Set.mem_iUnion.1 hxkCover with ⟨z, hxkCover⟩
    rcases Set.mem_iUnion.1 hxkCover with ⟨hz, hxkBall⟩
    have hcLe : c ≤ η z := by
      exact Finset.min'_le vals (η z)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
    have hkGradNe : gradient f (method.x k) ≠ 0 := by
      intro hkZero
      have hNormZero : ‖gradient f (method.x k)‖ = 0 := by simp [hkZero]
      rw [hNormZero] at hGradLower
      linarith
    have hkNonzero : method.g k ≠ 0 := by
      rw [← method.gradient_eq k]
      exact hkGradNe
    have hRestartDir :
        method.d k = -gradient f (method.x k) := by
      calc
        method.d k = -method.g k :=
          restartDirection_eq_negGradient
            (f := f) (method := method) hCrowderWolfe hNoZero hRestart
        _ = -gradient f (method.x k) := by rw [← method.gradient_eq k]
    have hExactOpt :
        LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
          LineSearch.profile f (method.x k) (method.d k) (τ z) :=
      (hCrowderWolfe.exactLineSearch k hkNonzero).optimal (le_of_lt (hτPos z))
    have hAcceptedLeTrial :
        f (method.x (k + 1)) ≤
          f (method.x k + τ z • (-gradient f (method.x k))) := by
      -- Rewrite the exact-line-search comparison through the restart-direction identity and the
      -- recorded iterate update.
      simpa [LineSearch.profile_apply, hCrowderWolfe.iterate_eq k hkNonzero, hRestartDir] using
        hExactOpt
    have hTrialGap :
        f (method.x k + τ z • (-gradient f (method.x k))) ≤
          f (method.x k) - η z :=
      hTrialDecrease z (method.x k) hxkBall
    have hηLe :
        η z ≤ f (method.x k) - f (method.x (k + 1)) := by
      linarith
    exact le_trans hcLe hηLe

/-- Helper for Chapter04 Theorem 4.3.2: when no zero gradient iterate occurs and the restart
period is positive, the gradients along the periodic restart subsequence `k ↦ k * n` tend to
`0`. -/
theorem restartGradientTendstoZero_of_noZero
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (hnPos : 0 < n)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    (hGradLipschitz :
      ∃ L : NNReal,
        LipschitzOnWith L (gradient f) (lowerLevelSetOn Set.univ f method.x0)) :
    Tendsto (fun j : ℕ ↦ gradient f (method.x (j * n))) atTop (nhds 0) := by
  have hGapTendsto :
      Tendsto (fun k : ℕ ↦ f (method.x k) - f (method.x (k + 1))) atTop (nhds 0) :=
    ConjugateGradientRun.CrowderWolfe.objectiveGap_tendstoZero_of_noZero
      (f := f) (method := method) hCrowderWolfe hNoZero hLevelSetBounded hC1
  have hNormTendsto :
      Tendsto (fun j : ℕ ↦ ‖gradient f (method.x (j * n))‖) atTop (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    rcases
        ConjugateGradientRun.CrowderWolfe.restartStep_uniformObjectiveDrop
          (f := f) (method := method) hCrowderWolfe hNoZero hLevelSetBounded
          hC1 hGradLipschitz hε with
      ⟨c, hcPos, hDrop⟩
    rcases Metric.tendsto_atTop.1 hGapTendsto c hcPos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro j hj
    have hjMulGe : N ≤ j * n := by
      have hOneLe : 1 ≤ n := Nat.succ_le_of_lt hnPos
      calc
        N ≤ j := hj
        _ ≤ j * n := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left j hOneLe
    have hGapAbs :
        |f (method.x (j * n)) - f (method.x (j * n + 1))| < c := by
      simpa [Real.dist_eq] using hN (j * n) hjMulGe
    have hGapLt :
        f (method.x (j * n)) - f (method.x (j * n + 1)) < c :=
      (abs_lt.mp hGapAbs).2
    by_contra hNotSmall
    have hNormLower : ε ≤ ‖gradient f (method.x (j * n))‖ := by
      by_contra hNormLt
      exact hNotSmall (by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hNormLt)
    have hGapGe :
        c ≤ f (method.x (j * n)) - f (method.x (j * n + 1)) := by
      have hRestart : j * n = 0 ∨ n ∣ (j * n) := Or.inr (dvd_mul_left n j)
      exact hDrop (j * n) hRestart hNormLower
    exact (not_lt_of_ge hGapGe hGapLt).elim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hNormTendsto

/-- Helper for Chapter04 Theorem 4.3.2: if a convergent iterate subsequence carries gradients
that converge to `0` along the same subsequence, then its limit point is stationary. -/
theorem isStationaryPoint_of_accumulationPoint_of_gradientSubseqTendstoZero
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {point : ConjugateGradientPoint n} {subsequence : ℕ → ℕ}
    (hTendsto : Tendsto (method.x ∘ subsequence) atTop (nhds point))
    (hGradSubseqTendsto :
      Tendsto (fun k : ℕ ↦ gradient f (method.x (subsequence k))) atTop (nhds 0)) :
    IsStationaryPoint f point := by
  have hPointMem :
      point ∈ closure (lowerLevelSetOn Set.univ f method.x0) := by
    -- Every subsequence term stays in the lower level set, so the subsequential limit lies in
    -- its closure.
    have hClosed :
        IsClosed (closure (lowerLevelSetOn Set.univ f method.x0)) :=
      isClosed_closure
    refine hClosed.mem_of_tendsto hTendsto ?_
    refine Filter.Eventually.of_forall ?_
    intro i
    exact subset_closure
      (ConjugateGradientRun.CrowderWolfe.x_mem_lowerLevelSetOn_univ
        (f := f) (method := method) hCrowderWolfe (subsequence i))
  have hGradContinuousAt : ContinuousAt (gradient f) point :=
    continuousAt_gradient_of_contDiffAt (f := f) (hC1 point hPointMem)
  have hGradAtPoint :
      Tendsto (fun k : ℕ ↦ gradient f (method.x (subsequence k))) atTop
        (nhds (gradient f point)) := by
    -- Continuity transports the iterate convergence through the gradient map at the limit point.
    exact hGradContinuousAt.tendsto.comp hTendsto
  rw [isStationaryPoint_iff]
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique hGradAtPoint hGradSubseqTendsto
  · exact (hC1 point hPointMem).differentiableAt_one

end ConjugateGradientRun.CrowderWolfe

open ConjugateGradientRun.CrowderWolfe

/-- Chapter04 Theorem 4.3.2 (stationary accumulation
point for the Crowder-Wolfe conjugate-gradient method): let `method` be the actual
Crowder-Wolfe conjugate-gradient run with exact line search and restart strategy, encoded by the
same-file bridge `ConjugateGradientRun.CrowderWolfe f method` on the generic infinite-sequence
owner `ConjugateGradientRun`. The bridge includes the minimal stationary-continuation condition
 needed to model the source algorithm faithfully once a zero gradient is reached. If the initial
 lower level set `lowerLevelSetOn Set.univ f method.x0` is bounded, `f` is continuously
 differentiable on that bounded level set, formalized here by the pointwise ambient `C¹`
 hypothesis on `closure (lowerLevelSetOn Set.univ f method.x0)` needed at accumulation points,
 and `gradient f` is Lipschitz continuous on the canonical lower level set, then the iterate
 sequence `method.x` admits a stationary accumulation point.
The same-file structure `ConjugateGradientRun.StationaryAccumulationPoint f method` remains the
canonical owner for the subsequence and limit-point witness data, and
`ConjugateGradientRun.StationaryAccumulationPoint.exists_iff` provides the proof-free bridge
between this bundled owner and the explicit source-facing existential formulation. -/
theorem crowderWolfeConjugateGradient_exists_stationaryAccumulationPoint
    (hCrowderWolfe : ConjugateGradientRun.CrowderWolfe f method)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    (hGradLipschitz :
      ∃ L : NNReal, LipschitzOnWith L (gradient f) (lowerLevelSetOn Set.univ f method.x0)) :
    ∃ point : ConjugateGradientPoint n, ∃ subsequence : ℕ → ℕ,
      StrictMono subsequence ∧
        Tendsto (method.x ∘ subsequence) atTop (nhds point) ∧
        IsStationaryPoint f point := by
  by_cases hZero : ∃ k : ℕ, method.g k = 0
  · rcases hZero with ⟨k, hk⟩
    -- A zero gradient iterate already gives the desired stationary accumulation point.
    exact
      ConjugateGradientRun.CrowderWolfe.exists_stationaryAccumulationPoint_of_gradient_eq_zero
        (f := f) (method := method) hCrowderWolfe hk
  · have hNoZero : ∀ k : ℕ, method.g k ≠ 0 := by
      intro k hk
      exact hZero ⟨k, hk⟩
    by_cases hn : n = 0
    · -- In dimension `0`, the ambient Euclidean space is subsingleton, so the no-zero branch
      -- cannot occur.
      have hg0 : method.g 0 = 0 := by
        subst hn
        exact Subsingleton.elim _ _
      exact False.elim ((hNoZero 0) hg0)
    · -- Route correction: use the periodic restart subsequence `k ↦ k * n` instead of the old
      -- over-strong full-sequence gradient convergence surface.
      have hnPos : 0 < n := Nat.pos_of_ne_zero hn
      have hRestartGrad :
          Tendsto (fun j : ℕ ↦ gradient f (method.x (j * n))) atTop (nhds 0) :=
        ConjugateGradientRun.CrowderWolfe.restartGradientTendstoZero_of_noZero
          (f := f) (method := method) hCrowderWolfe hNoZero hnPos
          hLevelSetBounded hC1 hGradLipschitz
      have hCompact :
          IsCompact (closure (lowerLevelSetOn Set.univ f method.x0)) :=
        hLevelSetBounded.isCompact_closure
      have hRestartMemClosure :
          ∀ j : ℕ, method.x (j * n) ∈
            closure (lowerLevelSetOn Set.univ f method.x0) := by
        intro j
        exact subset_closure
          (ConjugateGradientRun.CrowderWolfe.x_mem_lowerLevelSetOn_univ
            (f := f) (method := method) hCrowderWolfe (j * n))
      rcases hCompact.tendsto_subseq hRestartMemClosure with
        ⟨point, _, χ, hχStrictMono, hχTendsto⟩
      let subsequence : ℕ → ℕ := fun j ↦ χ j * n
      have hSubsequenceStrictMono : StrictMono subsequence := by
        intro i j hij
        exact Nat.mul_lt_mul_of_pos_right (hχStrictMono hij) hnPos
      have hSubsequenceTendsto :
          Tendsto (method.x ∘ subsequence) atTop (nhds point) := by
        convert hχTendsto using 1
        funext j
        rfl
      have hGradSubseqTendsto :
          Tendsto (fun j : ℕ ↦ gradient f (method.x (subsequence j))) atTop (nhds 0) := by
        convert hRestartGrad.comp hχStrictMono.tendsto_atTop using 1
        funext j
        rfl
      refine ⟨point, subsequence, hSubsequenceStrictMono, hSubsequenceTendsto, ?_⟩
      exact
        isStationaryPoint_of_accumulationPoint_of_gradientSubseqTendstoZero
          (f := f) (method := method) hCrowderWolfe hC1
          hSubsequenceTendsto hGradSubseqTendsto

end
