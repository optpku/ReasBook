/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.ConjugateGradient.Superquadratic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.Bridges
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_9
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter04.Assumption_4_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_2
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_4
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_2
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Rates
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3

noncomputable section

open Filter

section

variable {n : ℕ}

local notation "Point" => ConjugateGradientPoint n

structure HasRestartRateCoreAssumptions
    (f : Point → ℝ) (x0 : Point) (x : ℕ → Point) where
  contDiff : ContDiff ℝ 3 f
  exists_lower_hessianOn_univ : ∃ m > 0, HasHessianLowerBoundOn Set.univ f m
  exists_upper_hessianOn_univ : ∃ M > 0, HasHessianUpperBoundOn Set.univ f M

/-- Helper for Chapter04 Theorem 4.3.7: a stationary point under the domain-wide positive
Hessian bound is the unique global minimizer, hence it lies in the anchored lower level set. -/
lemma restartStationaryPoint_isUniqueGlobalMinimizer
    {f : Point → ℝ} {x0 : Point} {x : ℕ → Point}
    (hCore : HasRestartRateCoreAssumptions f x0 x)
    {xStar : Point}
    (hStationary : IsStationaryPoint f xStar) :
    xStar ∈ lowerLevelSetOn Set.univ f x0 ∧
      IsMinOn f Set.univ xStar ∧
      (∀ y : Point, IsMinOn f Set.univ y → y = xStar) := by
  let m : ℝ := Classical.choose hCore.exists_lower_hessianOn_univ
  have hm : 0 < m := (Classical.choose_spec hCore.exists_lower_hessianOn_univ).1
  have hLower : HasHessianLowerBoundOn Set.univ f m :=
    (Classical.choose_spec hCore.exists_lower_hessianOn_univ).2
  have hC2 : ContDiff ℝ 2 f := hCore.contDiff.of_le (by norm_num)
  have hStrong :
      ∃ c > 0, StrongConvexOn Set.univ c f := by
    -- Convert the domain-wide Hessian lower bound into the canonical strong-convexity owner.
    exact
      (exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)).2
        ⟨m, hm, by simpa [HasHessianLowerBoundOn] using hLower⟩
  rcases hStrong with ⟨c, hc, hStrong⟩
  have hConv : ConvexOn ℝ Set.univ f := by
    -- Strong convexity with positive modulus implies the convex surface needed for first-order
    -- optimality.
    exact (strongConvexOn_zero).1 (hStrong.mono hc.le)
  have hMin : IsMinOn f Set.univ xStar := by
    -- A stationary point of a convex objective is already a global minimizer.
    exact
      isMinOn_univ_of_isStationaryPoint_of_convex f xStar hConv hStationary
  have hStrict : StrictConvexOn ℝ Set.univ f :=
    hStrong.strictConvexOn hc
  have hUnique : ∀ y : Point, IsMinOn f Set.univ y → y = xStar := by
    intro y hy
    -- Strict convexity makes the global minimizer unique.
    simpa using (hStrict.eq_of_isMinOn hMin hy (by simp) (by simp)).symm
  refine ⟨?_, hMin, hUnique⟩
  -- The global minimizer sits below the anchor objective value.
  exact (mem_lowerLevelSetOn Set.univ f x0 xStar).2 ⟨by simp, hMin (by simp)⟩

/-- Helper for Chapter04 Theorem 4.3.7: if every convergent subsequence limit of the iterate
sequence equals `xStar`, then the full sequence converges to `xStar`. The compactness input is
recovered from the anchored lower level set supplied by the standing Chapter 4 assumptions. -/
lemma restartCore_tendsto_of_uniqueClusterPoint
    {f : Point → ℝ} {x0 xStar : Point} {x : ℕ → Point}
    (hCore : HasRestartRateCoreAssumptions f x0 x)
    (hxMem : ∀ k : ℕ, x k ∈ lowerLevelSetOn Set.univ f x0)
    (hClusterEq :
      ∀ {y : Point} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y = xStar) :
    Tendsto x atTop (nhds xStar) := by
  have hC2 : ContDiff ℝ 2 f := hCore.contDiff.of_le (by norm_num)
  have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f x0) := by
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        hCore.exists_lower_hessianOn_univ
  let K : Set Point := closure (lowerLevelSetOn Set.univ f x0)
  have hKCompact : IsCompact K := hLevelSetBounded.isCompact_closure
  have hxK : ∀ k : ℕ, x k ∈ K := by
    intro k
    exact subset_closure (hxMem k)
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  -- A subsequence that stays outside the `ε`-ball would contradict uniqueness of cluster points.
  by_contra hNotEventually
  have hNotNear : ¬ ∀ᶠ k in atTop, dist (x k) xStar < ε := by
    intro hEventuallyNear
    rcases Filter.eventually_atTop.1 hEventuallyNear with ⟨N, hN⟩
    exact hNotEventually ⟨N, hN⟩
  have hFrequentlyFar :
      ∃ᶠ k in atTop, ¬ dist (x k) xStar < ε :=
    Filter.not_eventually.1 hNotNear
  have hFrequentlyBad :
      ∃ᶠ k in atTop, x k ∈ K ∩ (Metric.ball xStar ε)ᶜ := by
    refine (hFrequentlyFar.and_eventually (Filter.Eventually.of_forall hxK)).mono ?_
    intro k hk
    refine ⟨hk.2, ?_⟩
    simpa [Metric.mem_ball] using hk.1
  have hBadClosed : IsClosed (K ∩ (Metric.ball xStar ε)ᶜ) :=
    hKCompact.isClosed.inter Metric.isOpen_ball.isClosed_compl
  have hBadCompact : IsCompact (K ∩ (Metric.ball xStar ε)ᶜ) :=
    hKCompact.of_isClosed_subset hBadClosed Set.inter_subset_left
  rcases hBadCompact.tendsto_subseq' hFrequentlyBad with
    ⟨y, hyBad, φ, hφ, hφTendsto⟩
  have hyEq : y = xStar := hClusterEq hφ hφTendsto
  have hyBall : y ∈ Metric.ball xStar ε := by
    simpa [Metric.mem_ball, hyEq] using hε
  exact hyBad.2 hyBall

/-- Helper for Chapter04 Theorem 4.3.7: an eventually zero error sequence is both big-`O` and
little-`o` of any scalar comparison sequence. This isolates the trivial post-termination branch
from the genuinely nonlinear restart-block estimates needed in the no-zero case. -/
lemma isBigOAndIsLittleO_of_eventuallyEq_zero
    {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} {v : ℕ → ℝ}
    (hzero : ∀ᶠ k in atTop, u k = 0) :
    (u =O[atTop] v) ∧ (u =o[atTop] v) := by
  constructor
  · -- An eventually zero numerator is bounded by the zero majorant.
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [hzero] with k hk
    simp [hk]
  · -- The same eventual zero identity meets every little-`o` tolerance.
    refine Asymptotics.IsLittleO.of_bound ?_
    intro c hc
    filter_upwards [hzero] with k hk
    have hBound : 0 ≤ c * ‖v k‖ := mul_nonneg hc.le (norm_nonneg _)
    simpa [hk] using hBound

/-- Helper for Chapter04 Theorem 4.3.7: exact line search on the nonnegative ray cannot stop at
`0` along a genuine descent direction. This isolates the positivity fact needed before upgrading a
ray minimum to a whole-line minimum. -/
private lemma exactLineSearch_pos_of_descent
    {f : Point → ℝ} {x d : Point} {α : ℝ}
    (hDescent : IsDescentDirectionAt f x d)
    (hExact : IsExactLineSearchStepOnNonnegativeRay f x d α) :
    0 < α := by
  by_contra hAlphaNonpos
  have hAlphaZero : α = 0 := by
    linarith [hExact.nonneg]
  -- A genuine descent ray strictly lowers the line-search objective for small positive parameters,
  -- so
  -- exact optimality on the ray cannot be attained at `0`.
  rcases hDescent.exists_localDecrease_lineSearchObjective with ⟨δ, hδPos, hDecrease⟩
  have hHalfNonneg : 0 ≤ δ / 2 := by
    positivity
  have hOptimal :
      LineSearch.profile f x d α ≤ LineSearch.profile f x d (δ / 2) :=
    hExact.optimal hHalfNonneg
  have hStrict :
      LineSearch.profile f x d (δ / 2) < LineSearch.profile f x d 0 := by
    refine hDecrease (δ / 2) ?_ ?_
    · positivity
    · linarith
  rw [hAlphaZero] at hOptimal
  linarith

/-- Helper for Chapter04 Theorem 4.3.7: for any recorded iterate/gradient sequence, an exact
line-search step along a genuine descent direction makes the next recorded gradient orthogonal to
the current search direction. -/
private lemma nextGradientOrthogonal_currentDirection_of_exactLineSearch
    {f : Point → ℝ} {x g d : ℕ → Point} {α : ℕ → ℝ} {k : ℕ}
    (hHasGradientAt : ∀ t : ℕ, HasGradientAt f (g t) (x t))
    (hExact : IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (hUpdate : x (k + 1) = x k + α k • d k)
    (hDescent : IsDescentDirectionAt f (x k) (d k)) :
    inner ℝ (g (k + 1)) (d k) = 0 := by
  have hAlphaPos : 0 < α k :=
    exactLineSearch_pos_of_descent hDescent hExact
  have hDerivZero :
      deriv (LineSearch.profile f (x k) (d k)) (α k) = 0 := by
    -- The accepted step lies in the interior of the nonnegative ray, so the ray minimizer is a
    -- local minimizer on the ambient line.
    exact (hExact.isMinOn.isLocalMin (Ici_mem_nhds hAlphaPos)).deriv_eq_zero
  have hDerivAccepted :
      deriv (LineSearch.profile f (x k) (d k)) (α k) =
        inner ℝ (g (k + 1)) (d k) := by
    -- Rewrite the next recorded gradient onto the accepted point before differentiating the
    -- one-dimensional line-search profile.
    have hGradAccepted :
        HasGradientAt f (g (k + 1)) (x k + α k • d k) := by
      simpa [hUpdate] using hHasGradientAt (k + 1)
    simpa using hGradAccepted.deriv_lineSearchObjective_apply
  rw [hDerivAccepted] at hDerivZero
  exact hDerivZero

/-- Helper for Chapter04 Theorem 4.3.7: inside one restart block, every stage strictly before the
endpoint `k * r + n` is a genuine nonrestart stage. The stronger shape `i < n → ¬ r ∣ (k*r+i+1)`
is false when `n = r` and `i = r - 1`, so the transport proof should use this corrected
`i + 1 < n` window statement instead. -/
private lemma restartWindow_noInternalRestart
    {r k i : ℕ}
    (hnr : n ≤ r)
    (hi : i + 1 < n) :
    ¬ r ∣ (k * r + (i + 1)) := by
  intro h
  have hd := (Nat.dvd_add_right (dvd_mul_left r k)).mp h
  exact (not_le_of_gt (hi.trans_le hnr)) (Nat.le_of_dvd (Nat.succ_pos _) hd)

/-- Helper for Chapter04 Theorem 4.3.7: a stationary point under a positive domain-wide Hessian
lower bound is already a global minimizer on `Set.univ`. -/
private lemma stationaryPoint_isMinOn_univ_of_lowerHessianBound
    {f : Point → ℝ} {xStar : Point} {m : ℝ}
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hLower : HasHessianLowerBoundOn Set.univ f m)
    (hStationary : IsStationaryPoint f xStar) :
    IsMinOn f Set.univ xStar := by
  have hStrong :
      ∃ c > 0, StrongConvexOn Set.univ c f := by
    -- Convert the global Hessian lower bound into the strong-convexity owner used by the
    -- first-order optimality API.
    exact
      (exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)).2
        ⟨m, hm, by simpa [HasHessianLowerBoundOn] using hLower⟩
  rcases hStrong with ⟨c, hc, hStrong⟩
  have hConv : ConvexOn ℝ Set.univ f := by
    -- Strong convexity with a positive modulus implies the ambient convexity needed below.
    exact (strongConvexOn_zero).1 (hStrong.mono hc.le)
  exact
    isMinOn_univ_of_isStationaryPoint_of_convex f xStar hConv hStationary

/-- Helper for Chapter04 Theorem 4.3.7: a stationary point under a domain-wide lower Hessian
bound controls the objective gap from below by the squared distance to that point. -/
private lemma stationaryValue_lowerBound_onUniv
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (m : ℝ)
    (hLower : HasHessianLowerBoundOn Set.univ f m)
    {xStar y : Point}
    (hm : 0 < m)
    (hStationary : IsStationaryPoint f xStar) :
    (1 / 2 : ℝ) * m * dist y xStar ^ (2 : ℕ) ≤ f y - f xStar := by
  let ε : ℝ := dist y xStar + 1
  have hLocalMin : IsLocalMin f xStar := by
    -- The lower Hessian bound makes the stationary point a global minimizer, hence a local one.
    have hMin :
        IsMinOn f Set.univ xStar :=
      stationaryPoint_isMinOn_univ_of_lowerHessianBound hC2 hm hLower hStationary
    simpa [isLocalMinOn_univ_iff] using hMin.localize
  have hyBall : y ∈ Metric.ball xStar ε := by
    -- Choose a radius that trivially contains the evaluation point `y`.
    simp [ε, Metric.mem_ball]
  have hLowerQuadratic :
      ∀ z ∈ Metric.ball xStar ε, ∀ u : Point,
        m * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ u ((fderiv ℝ (gradient f) z) u) := by
    intro z hz u
    -- Rewrite the project Hessian bound into the one-dimensional Taylor owner used by
    -- `minimizerValue_lowerBound_of_hessianQuadratic_bounds`.
    have hDiagEq :
        (iteratedFDeriv ℝ 2 f z) ![u, u] = inner ℝ u ((fderiv ℝ (gradient f) z) u) :=
      iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt hC2.contDiffAt
    rw [← hDiagEq]
    exact hLower z (by simp) u
  have hLowerBall :
      (1 / 2 : ℝ) * m * ‖y - xStar‖ ^ (2 : ℕ) ≤ f y - f xStar := by
    simpa [ε] using
      minimizerValue_lowerBound_of_hessianQuadratic_bounds
        f
        xStar
        ε
        hLocalMin
        (by simpa using hC2.contDiffOn)
        y
        m
        hLowerQuadratic
        hyBall
  simpa [dist_eq_norm] using hLowerBall

/-- Helper for Chapter04 Theorem 4.3.7: a stationary point under a domain-wide upper Hessian
bound controls the objective gap from above by the squared distance to that point. -/
private lemma stationaryValue_upperBound_onUniv
    (f : Point → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (M : ℝ)
    (hUpper : HasHessianUpperBoundOn Set.univ f M)
    {xStar y : Point}
    {m : ℝ}
    (hm : 0 < m)
    (hLower : HasHessianLowerBoundOn Set.univ f m)
    (hStationary : IsStationaryPoint f xStar) :
    f y - f xStar ≤ (1 / 2 : ℝ) * M * dist y xStar ^ (2 : ℕ) := by
  let ε : ℝ := dist y xStar + 1
  have hLocalMin : IsLocalMin f xStar := by
    -- Reuse the lower-bound owner to localize the stationary point as a genuine minimizer.
    have hMin :
        IsMinOn f Set.univ xStar :=
      stationaryPoint_isMinOn_univ_of_lowerHessianBound hC2 hm hLower hStationary
    simpa [isLocalMinOn_univ_iff] using hMin.localize
  have hyBall : y ∈ Metric.ball xStar ε := by
    -- The same radius works for the upper Taylor remainder estimate.
    simp [ε, Metric.mem_ball]
  have hUpperQuadratic :
      ∀ z ∈ Metric.ball xStar ε, ∀ u : Point,
        inner ℝ u ((fderiv ℝ (gradient f) z) u) ≤ M * ‖u‖ ^ (2 : ℕ) := by
    intro z hz u
    -- Normalize the Hessian bound to the quadratic-form spelling used by the Chapter 2 lemma.
    have hDiagEq :
        (iteratedFDeriv ℝ 2 f z) ![u, u] = inner ℝ u ((fderiv ℝ (gradient f) z) u) :=
      iteratedFDerivDiag_eq_inner_fderivGradient_of_contDiffAt hC2.contDiffAt
    rw [← hDiagEq]
    exact hUpper z (by simp) u
  have hUpperBall :
      f y ≤ (1 / 2 : ℝ) * M * ‖y - xStar‖ ^ (2 : ℕ) + f xStar := by
    simpa [ε] using
      minimizerValue_upperBound_of_hessianQuadratic_bounds
        f
        xStar
        ε
        hLocalMin
        (by simpa using hC2.contDiffOn)
        y
        M
        hUpperQuadratic
        hyBall
  have hUpperGap :
      f y - f xStar ≤ (1 / 2 : ℝ) * M * ‖y - xStar‖ ^ (2 : ℕ) := by
    linarith [hUpperBall]
  simpa [dist_eq_norm] using hUpperGap

namespace PolakRibierePolyakConjugateGradientMethod

/-- Chapter 4.3.7 PRP source-facing setup: the shared Chapter 4 `(A1)`/`(A2)` Hessian package
holds at `method.x0`, the restart period is positive, every `r`-th search direction is reset to
steepest descent, and the generated sequence stays fixed once a recorded gradient vanishes. This
matches the source theorem without adding the extra internal block-local restriction `n ≤ r`. -/
structure HasSourceRestartRateAssumptions {f : Point → ℝ}
    (method : PolakRibierePolyakConjugateGradientMethod n f) (r : ℕ) extends
    HasBoundedLowerLevelSetHessianBounds f method.x0 where
  restartPeriod_pos : 0 < r
  periodicRestart : ∀ k : ℕ, method.d (k * r) = -method.g (k * r)
  stationaryContinuation : ∀ k : ℕ, method.g k = 0 → method.x (k + 1) = method.x k

/-- Chapter 4.3.7 PRP setup: the common restart-rate assumptions hold for the PRP iterates, the
restart period is positive with `0 < r`, the source `n`-step window stays inside one restart
block with `n ≤ r`, the shared Chapter 4 `(A1)`/`(A2)` package
is reused through `HasBoundedLowerLevelSetHessianBounds f method.x0`, every `r`-th search
direction is reset to steepest descent, and the generated sequence stays fixed once a recorded
gradient vanishes. -/
structure HasRestartRateAssumptions {f : Point → ℝ}
    (method : PolakRibierePolyakConjugateGradientMethod n f) (r : ℕ) extends
    HasSourceRestartRateAssumptions method r where
  nStepWindow_le_restartPeriod : n ≤ r

instance {f : Point → ℝ}
    {method : PolakRibierePolyakConjugateGradientMethod n f} {r : ℕ} :
    Coe (HasRestartRateAssumptions method r) (HasSourceRestartRateAssumptions method r) where
  coe := HasRestartRateAssumptions.toHasSourceRestartRateAssumptions

theorem HasSourceRestartRateAssumptions.iteratesMem {f : Point → ℝ}
    {method : PolakRibierePolyakConjugateGradientMethod n f} {r : ℕ}
    (h : HasSourceRestartRateAssumptions method r) (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 :=
  prp_x_mem_lowerLevelSetOn_univ f method h.stationaryContinuation k

private theorem HasSourceRestartRateAssumptions.toHasRestartRateCoreAssumptions {f : Point → ℝ}
    {method : PolakRibierePolyakConjugateGradientMethod n f} {r : ℕ}
    (h : HasSourceRestartRateAssumptions method r) :
    HasRestartRateCoreAssumptions f method.x0 method.x :=
  { contDiff := h.contDiff
    exists_lower_hessianOn_univ := h.exists_lower_hessianOn_univ
    exists_upper_hessianOn_univ := h.exists_upper_hessianOn_univ }

theorem HasRestartRateAssumptions.iteratesMem {f : Point → ℝ}
    {method : PolakRibierePolyakConjugateGradientMethod n f} {r : ℕ}
    (h : HasRestartRateAssumptions method r) (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 :=
  HasSourceRestartRateAssumptions.iteratesMem h.toHasSourceRestartRateAssumptions k

private theorem HasRestartRateAssumptions.toHasRestartRateCoreAssumptions {f : Point → ℝ}
    {method : PolakRibierePolyakConjugateGradientMethod n f} {r : ℕ}
    (h : HasRestartRateAssumptions method r) :
    HasRestartRateCoreAssumptions f method.x0 method.x :=
  HasSourceRestartRateAssumptions.toHasRestartRateCoreAssumptions
    h.toHasSourceRestartRateAssumptions

/-- The canonical Chapter 4 source point `x*` for a PRP restart run is the unique global
minimizer supplied by `Theorem 4.3.3` under the shared Chapter 4 Hessian package and the
restart-run stationary-continuation hypothesis. -/
noncomputable def restartRatePoint {f : Point → ℝ}
    (method : PolakRibierePolyakConjugateGradientMethod n f) (r : ℕ)
    (h : HasSourceRestartRateAssumptions method r) : Point := by
  let hBounds := h.toHasRestartRateCoreAssumptions
  have hC2 : ContDiff ℝ 2 f := hBounds.contDiff.of_le (by norm_num)
  have hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0) := by
    exact
      lowerLevelSetOn_convex_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        hBounds.exists_lower_hessianOn_univ
  let m : ℝ := Classical.choose hBounds.exists_lower_hessianOn_univ
  have hmLowerOnUniv : m > 0 ∧ HasHessianLowerBoundOn Set.univ f m :=
    Classical.choose_spec hBounds.exists_lower_hessianOn_univ
  have hmLower : m > 0 ∧ HasLowerLevelHessianLowerBound Set.univ f method.x0 m := by
    refine ⟨hmLowerOnUniv.1, hmLowerOnUniv.2.mono ?_⟩
    intro x hx
    simp
  have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0) := by
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        hBounds.exists_lower_hessianOn_univ
  exact
    Classical.choose <|
      polakRibierePolyakConjugateGradient_tendsto_uniqueGlobalMinimizer
        f
        hC2
        method
        h.stationaryContinuation
        hLevelSetConvex
        hLevelSetBounded
        m
        hmLower.1
        hmLower.2

end PolakRibierePolyakConjugateGradientMethod

/-- Helper for Chapter04 Theorem 4.3.7: the PRP restart source point chosen from
`Theorem 4.3.3` packages the same explicit minimizer, convergence, and stationary-point data
used later by the rate wrappers. -/
lemma prpRestartRatePoint_spec
    {f : Point → ℝ}
    (method : PolakRibierePolyakConjugateGradientMethod n f)
    (r : ℕ)
    (h : PolakRibierePolyakConjugateGradientMethod.HasSourceRestartRateAssumptions method r) :
    IsMinOn f Set.univ
        (PolakRibierePolyakConjugateGradientMethod.restartRatePoint method r h) ∧
      (∀ y : Point,
        IsMinOn f Set.univ y →
          y = PolakRibierePolyakConjugateGradientMethod.restartRatePoint method r h) ∧
      Tendsto method.x atTop
        (nhds (PolakRibierePolyakConjugateGradientMethod.restartRatePoint method r h)) ∧
      IsStationaryPoint f
        (PolakRibierePolyakConjugateGradientMethod.restartRatePoint method r h) := by
  let hBounds : HasRestartRateCoreAssumptions f method.x0 method.x :=
    h.toHasRestartRateCoreAssumptions
  let xStar := PolakRibierePolyakConjugateGradientMethod.restartRatePoint method r h
  have hC2 : ContDiff ℝ 2 f := hBounds.contDiff.of_le (by norm_num)
  have hLevelSetConvex : Convex ℝ (lowerLevelSetOn Set.univ f method.x0) := by
    -- Route correction: unpack the `restartRatePoint` witness once, then recover stationarity
    -- from convex first-order optimality instead of repeating `Classical.choose_spec` at each use.
    exact
      lowerLevelSetOn_convex_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        hBounds.exists_lower_hessianOn_univ
  let m : ℝ := Classical.choose hBounds.exists_lower_hessianOn_univ
  have hmLowerOnUniv : m > 0 ∧ HasHessianLowerBoundOn Set.univ f m :=
    Classical.choose_spec hBounds.exists_lower_hessianOn_univ
  have hmLower : m > 0 ∧ HasLowerLevelHessianLowerBound Set.univ f method.x0 m := by
    refine ⟨hmLowerOnUniv.1, hmLowerOnUniv.2.mono ?_⟩
    intro x hx
    simp
  have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0) := by
    -- The same bounded lower level set from the source-point construction is the compactness input
    -- for the chosen minimizer package.
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        hBounds.exists_lower_hessianOn_univ
  have hChosen :
      IsMinOn f Set.univ xStar ∧
        (∀ y : Point, IsMinOn f Set.univ y → y = xStar) ∧
        Tendsto method.x atTop (nhds xStar) := by
    -- Read back the data stored in the `Classical.choose` definition of `restartRatePoint`.
    simpa [xStar, PolakRibierePolyakConjugateGradientMethod.restartRatePoint, hBounds, m] using
      (Classical.choose_spec <|
        polakRibierePolyakConjugateGradient_tendsto_uniqueGlobalMinimizer
          f
          hC2
          method
          h.stationaryContinuation
          hLevelSetConvex
          hLevelSetBounded
          m
          hmLower.1
          hmLower.2)
  have hDiff : DifferentiableAt ℝ f xStar := by
    -- The global `C³` hypothesis gives the differentiability needed for the first-order
    -- minimizer criterion at the chosen source point.
    exact ((hBounds.contDiff.of_le (by norm_num) : ContDiff ℝ 1 f).contDiffAt).differentiableAt_one
  have hStrong :
      ∃ c > 0, StrongConvexOn Set.univ c f := by
    -- Convert the ambient Hessian lower bound into the convex owner required by
    -- `isMinOn_univ_iff_gradient_eq_zero_of_convex`.
    exact
      (exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)).2
        ⟨m, hmLowerOnUniv.1, by simpa [HasHessianLowerBoundOn] using hmLowerOnUniv.2⟩
  rcases hStrong with ⟨c, hc, hStrong⟩
  have hConv : ConvexOn ℝ Set.univ f := by
    -- Strong convexity with positive modulus implies the ambient convexity needed for the
    -- first-order optimality equivalence.
    exact (strongConvexOn_zero).1 (hStrong.mono hc.le)
  have hGradZero : gradient f xStar = 0 :=
    (isMinOn_univ_iff_gradient_eq_zero_of_convex f xStar hConv hDiff).1 hChosen.1
  have hStationary : IsStationaryPoint f xStar :=
    (isStationaryPoint_iff f xStar).2 ⟨hGradZero, hDiff⟩
  exact ⟨hChosen.1, hChosen.2.1, hChosen.2.2, hStationary⟩

namespace ConjugateGradientRun


variable {w : ℝ}

/-- A restart candidate. The choices 0 and 1 recover FR and PRP respectively. -/
def weightedCandidate (w : ℝ) (g y d : Point) : Point :=
  -y + NonlinearCG.coeff w g y • d

@[simp] theorem weightedCandidate_zero (g y d : Point) :
    weightedCandidate 0 g y d = restartFRCandidateDirection g y d := by
  simp [weightedCandidate, NonlinearCG.coeff, restartFRCandidateDirection, fletcherReevesCoefficient]

@[simp] theorem weightedCandidate_one (g y d : Point) :
    weightedCandidate 1 g y d = -y + polakRibierePolyakBeta g y • d := by
  simp [weightedCandidate, NonlinearCG.coeff, polakRibierePolyakBeta]

/-- Exact line search, stationary continuation and periodic restarts.
Only nonrestart indices use the candidate. The ascent test is included as in
Algorithm 4.2.2 and is shown to be inactive under exact line search. -/
structure RestartWeightedCG
    (f : Point → ℝ) (method : ConjugateGradientRun Point f) (r : ℕ) (w : ℝ) : Prop where
  restartPeriod_pos : 0 < r
  stationaryContinuation : method.HasStationaryContinuation
  exactLineSearch :
    ∀ k : ℕ, method.g k ≠ 0 →
      IsExactLineSearchStepOnNonnegativeRay f (method.x k) (method.d k) (method.α k)
  iterate_eq :
    ∀ k : ℕ, method.g k ≠ 0 →
      method.x (k + 1) = method.x k + method.α k • method.d k
  periodicRestart : ∀ k : ℕ, method.d (k * r) = -method.g (k * r)
  restartAtAscent :
    ∀ k : ℕ, method.g k ≠ 0 → method.g (k + 1) ≠ 0 → ¬ r ∣ (k + 1) →
      0 <
        dotProduct
          (weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k))
          (method.g (k + 1)) →
      method.d (k + 1) = -method.g (k + 1)
  continueStep :
    ∀ k : ℕ, method.g k ≠ 0 → method.g (k + 1) ≠ 0 → ¬ r ∣ (k + 1) →
      dotProduct
          (weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k))
          (method.g (k + 1)) ≤
        0 →
      method.d (k + 1) =
        weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k)

/-- Chapter 4.3.7 source-facing restart conjugate-gradient assumptions on the genuine infinite
iterate sequence. This packages the textbook restart-run data without adding the extra internal
restriction `n ≤ r`. -/
structure HasSourceRestartRateAssumptions {f : Point → ℝ}
    (method : ConjugateGradientRun Point f) (r : ℕ) (w : ℝ) extends
    HasRestartRateCoreAssumptions f method.x0 method.x,
    RestartWeightedCG f method r w

/-- Chapter 4.3.7 restart conjugate-gradient rate assumptions: the common restart-rate assumptions
hold for the genuine infinite-sequence restart conjugate-gradient run with restart period `r`,
and the source `n`-step window stays inside one restart block with `n ≤ r`. -/
structure HasRestartRateAssumptions {f : Point → ℝ}
    (method : ConjugateGradientRun Point f) (r : ℕ) (w : ℝ) extends
    HasSourceRestartRateAssumptions method r w where
  nStepWindow_le_restartPeriod : n ≤ r

instance {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ} :
    Coe (HasRestartRateAssumptions method r w) (HasSourceRestartRateAssumptions method r w) where
  coe := HasRestartRateAssumptions.toHasSourceRestartRateAssumptions

theorem HasSourceRestartRateAssumptions.iteratesMem {f : Point → ℝ}
    {method : ConjugateGradientRun Point f} {r : ℕ}
    (h : HasSourceRestartRateAssumptions method r w) (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 := by
  induction k with
  | zero =>
      simp [lowerLevelSetOn, method.x_zero]
  | succ k ih =>
      by_cases hk : method.g k = 0
      · have hEq : method.x (k + 1) = method.x k :=
          h.toRestartWeightedCG.stationaryContinuation k hk
        simpa [hEq] using ih
      · have hfxk : f (method.x k) ≤ f method.x0 :=
          ((mem_lowerLevelSetOn Set.univ f method.x0 (method.x k)).1 ih).2
        have hmin :
            LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
              LineSearch.profile f (method.x k) (method.d k) 0 :=
          (h.toRestartWeightedCG.exactLineSearch k hk).optimal (by simp)
        have hfxsucc : f (method.x (k + 1)) ≤ f (method.x k) := by
          simpa [LineSearch.profile_apply, LineSearch.profile_zero,
            h.toRestartWeightedCG.iterate_eq k hk] using hmin
        exact (mem_lowerLevelSetOn Set.univ f method.x0 (method.x (k + 1))).2
          ⟨by simp, le_trans hfxsucc hfxk⟩

/-- Helper for Chapter04 Theorem 4.3.7: exact line search and stationary continuation keep every
restart conjugate-gradient iterate in the anchored lower level set. -/
private theorem restartWeightedCG_x_mem_lowerLevelSetOn_univ
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 := by
  induction k with
  | zero =>
      -- The initial iterate belongs to its own anchored lower level set.
      simp [lowerLevelSetOn, method.x_zero]
  | succ k ih =>
      by_cases hk : method.g k = 0
      · -- Stationary continuation freezes the iterate once the run reaches a zero gradient.
        have hEq : method.x (k + 1) = method.x k :=
          hRestartCG.stationaryContinuation k hk
        simpa [hEq] using ih
      · -- Exact line search compares the accepted step with the zero trial step on the same ray.
        have hfxk : f (method.x k) ≤ f method.x0 :=
          ((mem_lowerLevelSetOn Set.univ f method.x0 (method.x k)).1 ih).2
        have hmin :
            LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
              LineSearch.profile f (method.x k) (method.d k) 0 :=
          (hRestartCG.exactLineSearch k hk).optimal (by simp)
        have hfxsucc : f (method.x (k + 1)) ≤ f (method.x k) := by
          simpa [LineSearch.profile_apply, LineSearch.profile_zero,
            hRestartCG.iterate_eq k hk] using hmin
        exact (mem_lowerLevelSetOn Set.univ f method.x0 (method.x (k + 1))).2
          ⟨by simp, le_trans hfxsucc hfxk⟩

theorem HasRestartRateAssumptions.iteratesMem {f : Point → ℝ}
    {method : ConjugateGradientRun Point f} {r : ℕ}
    (h : HasRestartRateAssumptions method r w) (k : ℕ) :
    method.x k ∈ lowerLevelSetOn Set.univ f method.x0 :=
  HasSourceRestartRateAssumptions.iteratesMem h.toHasSourceRestartRateAssumptions k

/-- Helper for Chapter04 Theorem 4.3.7: every restart index divisible by `r` resets the
direction to steepest descent. -/
private theorem restartDirection_eq_negGradient
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    {k : ℕ} (hRestart : r ∣ k) :
    method.d k = -method.g k := by
  rcases hRestart with ⟨j, rfl⟩
  -- The owner stores the restart identity on the canonical block indices `j * r`.
  simpa [Nat.mul_comm] using hRestartCG.periodicRestart j

/-- Helper for Chapter04 Theorem 4.3.7: once a restart conjugate-gradient search direction is
descent, exact line search makes the next gradient orthogonal to that direction. -/
private theorem restartWeightedCGInnerNextGradientDirection_eq_zero
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    {k : ℕ} (hk : method.g k ≠ 0)
    (hDescent : IsDescentDirectionAt f (method.x k) (method.d k)) :
    inner ℝ (method.g (k + 1)) (method.d k) = 0 := by
  -- Reuse the generic exact-line-search orthogonality owner on the concrete restart-FR step.
  exact
    nextGradientOrthogonal_currentDirection_of_exactLineSearch
      method.hasGradientAt
      (hRestartCG.exactLineSearch k hk)
      (hRestartCG.iterate_eq k hk)
      hDescent

/-- Helper for Chapter04 Theorem 4.3.7: every nonstationary restart conjugate-gradient search
direction satisfies the exact descent identity `⟪g_k, d_k⟫ = -‖g_k‖²`. -/
private theorem restartWeightedCGInnerGradientDirection_eq_negSq
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w) :
    ∀ k : ℕ, method.g k ≠ 0 →
      inner ℝ (method.g k) (method.d k) = -‖method.g k‖ ^ (2 : ℕ) := by
  intro k
  induction k with
  | zero =>
      intro hk
      -- The initial stage is a restart stage, so the direction is steepest descent.
      have hRestart : r ∣ 0 := by simp
      rw [restartDirection_eq_negGradient hRestartCG hRestart]
      simp [inner_neg_right]
  | succ k ih =>
      intro hkNext
      have hk : method.g k ≠ 0 := by
        intro hkZero
        have hkNextZero :
            method.g (k + 1) = 0 :=
          method.g_eq_zero_of_gradient_eq_zero
            hRestartCG.stationaryContinuation hkZero (Nat.le_succ k)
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
        restartWeightedCGInnerNextGradientDirection_eq_zero hRestartCG hk hDescentPrev
      by_cases hPeriod : r ∣ (k + 1)
      · -- A periodic restart resets the next direction to steepest descent.
        rw [restartDirection_eq_negGradient hRestartCG hPeriod]
        simp [inner_neg_right]
      · by_cases hAscent :
            0 <
              dotProduct
                (weightedCandidate w
                  (method.g k) (method.g (k + 1)) (method.d k))
                (method.g (k + 1))
        · -- The ascent-test branch also resets to steepest descent.
          rw [hRestartCG.restartAtAscent k hk hkNext hPeriod hAscent]
          simp [inner_neg_right]
        · -- Otherwise the stored candidate update survives and the carry term is orthogonal.
          rw [hRestartCG.continueStep k hk hkNext hPeriod (le_of_not_gt hAscent)]
          calc
            inner ℝ (method.g (k + 1))
                (weightedCandidate w
                  (method.g k) (method.g (k + 1)) (method.d k)) =
                inner ℝ (method.g (k + 1)) (-method.g (k + 1)) +
                  inner ℝ (method.g (k + 1))
                    (NonlinearCG.coeff w
                      (method.g k) (method.g (k + 1)) • method.d k) := by
              simp [weightedCandidate, inner_add_right]
            _ = -‖method.g (k + 1)‖ ^ (2 : ℕ) +
                NonlinearCG.coeff w (method.g k) (method.g (k + 1)) *
                  inner ℝ (method.g (k + 1)) (method.d k) := by
              simp [inner_neg_right, inner_smul_right]
            _ = -‖method.g (k + 1)‖ ^ (2 : ℕ) := by
              simp [hOrthPrev]

/-- Helper for Chapter04 Theorem 4.3.7: the restart conjugate-gradient candidate direction has
nonpositive pairing with the next gradient, so the ascent branch is algebraically impossible. -/
private theorem restartCandidateInner_eq_negSq
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    {k : ℕ} (hk : method.g k ≠ 0) :
    dotProduct
        (weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k))
        (method.g (k + 1)) =
      -‖method.g (k + 1)‖ ^ (2 : ℕ) := by
  -- The exact descent identity at stage `k` makes the accepted step orthogonal to `d_k`,
  -- so only the `-g_(k+1)` part of the candidate contributes to the pairing.
  have hDescent : IsDescentDirectionAt f (method.x k) (method.d k) := by
    rw [IsDescentDirectionAt, method.gradient_eq k,
      restartWeightedCGInnerGradientDirection_eq_negSq hRestartCG k hk]
    have hNormSqPos : 0 < ‖method.g k‖ ^ (2 : ℕ) := by positivity
    linarith
  have hOrth :
      inner ℝ (method.g (k + 1)) (method.d k) = 0 :=
    restartWeightedCGInnerNextGradientDirection_eq_zero hRestartCG hk hDescent
  calc
    dotProduct
        (weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k))
        (method.g (k + 1)) =
      inner ℝ (method.g (k + 1))
        (weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k)) := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    _ = inner ℝ (method.g (k + 1)) (-method.g (k + 1)) +
          inner ℝ (method.g (k + 1))
            (NonlinearCG.coeff w (method.g k) (method.g (k + 1)) • method.d k) := by
          simp [weightedCandidate, inner_add_right]
    _ = -‖method.g (k + 1)‖ ^ (2 : ℕ) +
          NonlinearCG.coeff w (method.g k) (method.g (k + 1)) *
            inner ℝ (method.g (k + 1)) (method.d k) := by
          simp [inner_neg_right, inner_smul_right]
    _ = -‖method.g (k + 1)‖ ^ (2 : ℕ) := by
          simp [hOrth]

/-- Helper for Chapter04 Theorem 4.3.7: on every nonrestart nonzero stage, the restart
conjugate-gradient owner must take the continuation branch with the canonical candidate direction. -/
private theorem restartWeightedCG_nonrestartDirection_eq_candidate
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    {k : ℕ} (hk : method.g k ≠ 0) (hkNext : method.g (k + 1) ≠ 0)
    (hPeriod : ¬ r ∣ (k + 1)) :
    method.d (k + 1) =
      weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k) := by
  -- The candidate pairing is exactly `-‖g_(k+1)‖²`, so the ascent restart guard is never
  -- satisfied on a genuine nonrestart step.
  have hNonpos :
      dotProduct
          (weightedCandidate w (method.g k) (method.g (k + 1)) (method.d k))
          (method.g (k + 1)) ≤
        0 := by
    rw [restartCandidateInner_eq_negSq hRestartCG hk]
    have hNormSqNonneg : 0 ≤ ‖method.g (k + 1)‖ ^ (2 : ℕ) := by positivity
    linarith
  exact hRestartCG.continueStep k hk hkNext hPeriod hNonpos

/-- Helper for Chapter04 Theorem 4.3.7: along an aligned restart block, every stage strictly
before the source endpoint `q * r + n` is a genuine continuation stage, so the recorded restart
conjugate-gradient direction matches the canonical candidate recurrence. -/
private theorem restartAlignedBlockUsesCandidateRecurrence
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestart : ConjugateGradientRun.HasRestartRateAssumptions method r w)
    (hNoZero : ∀ t : ℕ, method.g t ≠ 0)
    {q i : ℕ} (hi : i + 1 < n) :
    method.d (q * r + (i + 1)) =
      weightedCandidate w
        (method.g (q * r + i))
        (method.g (q * r + (i + 1)))
        (method.d (q * r + i)) := by
  have hNonrestart : ¬ r ∣ (q * r + i + 1) := by
    -- The source window hypothesis `i + 1 < n ≤ r` rules out a second restart inside the same
    -- aligned block.
    simpa [Nat.add_assoc] using
      @restartWindow_noInternalRestart n r q i
        hRestart.nStepWindow_le_restartPeriod
        hi
  -- With no internal restart and no zero gradient, the owner must follow the stored candidate
  -- recurrence at this aligned stage.
  simpa [Nat.add_assoc] using
    @restartWeightedCG_nonrestartDirection_eq_candidate n w
      f method r
      hRestart.toRestartWeightedCG
      (q * r + i)
      (hNoZero (q * r + i))
      (hNoZero (q * r + (i + 1)))
      hNonrestart

/-- Helper for Chapter04 Theorem 4.3.7: if the restart conjugate-gradient run never reaches a zero
gradient, the one-step objective gaps converge to `0`. -/
private theorem objectiveGap_tendstoZero_of_noZero
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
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
        have hStep :
            f (method.x (b + 1)) ≤ f (method.x b) := by
          have hOptimal :
              LineSearch.profile f (method.x b) (method.d b) (method.α b) ≤
                LineSearch.profile f (method.x b) (method.d b) 0 :=
            (hRestartCG.exactLineSearch b (hNoZero b)).optimal (by simp)
          simpa [LineSearch.profile_apply, LineSearch.profile_zero,
            hRestartCG.iterate_eq b (hNoZero b)] using hOptimal
        exact le_trans hStep ih
  have hRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (method.x k)) := by
    have hImageBddBelow :
        BddBelow (f '' lowerLevelSetOn Set.univ f method.x0) :=
      ConjugateGradientRun.CrowderWolfe.objective_bddBelow_image_lowerLevelSet
        f method hLevelSetBounded hC1
    -- Every iterate stays in the same anchored lower level set.
    refine hImageBddBelow.mono ?_
    rintro y ⟨k, rfl⟩
    exact ⟨method.x k,
      restartWeightedCG_x_mem_lowerLevelSetOn_univ hRestartCG k,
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

/-- Helper for Chapter04 Theorem 4.3.7: a fixed positive lower bound on the restart-stage
gradient norm forces a fixed positive objective drop at those restart stages. -/
private theorem restartStep_uniformObjectiveDrop
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ k : ℕ, r ∣ k →
      ε ≤ ‖gradient f (method.x k)‖ →
      c ≤ f (method.x k) - f (method.x (k + 1)) := by
  classical
  let LevelSet := lowerLevelSetOn Set.univ f method.x0
  let Kε : Set Point :=
    closure LevelSet ∩ {x : Point | ε ≤ ‖gradient f x‖}
  have hKεClosed : IsClosed Kε := by
    -- Route correction: reuse the compact subset of level-set closure points whose gradient norm
    -- stays above `ε`, then extract a uniform short-ray decrease there.
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxClosure : x ∈ closure LevelSet
    · have hxLt : ‖gradient f x‖ < ε := by
        have hxNotGe : ¬ ε ≤ ‖gradient f x‖ := by
          intro hxGe
          exact hx ⟨hxClosure, hxGe⟩
        exact lt_of_not_ge hxNotGe
      rcases
          ConjugateGradientRun.CrowderWolfe.exists_ball_gradientNorm_lt_of_lt
            f method hC1 hxClosure hxLt with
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
        ∀ y : Point, y ∈ Metric.ball (z : Point) ρ →
          f (y + τ • (-gradient f y)) ≤ f y - η := by
    intro z
    exact
      ConjugateGradientRun.CrowderWolfe.exists_ball_trialDecrease_of_gradient_lowerBound
        f method hC1 hε z.2.1 z.2.2
  choose ρ hρPos τ hτPos η hηPos hTrialDecrease using hEach
  obtain ⟨t, htcover⟩ :=
    hKεCompact.elim_finite_subcover
      (fun z : Kε ↦ Metric.ball (z : Point) (ρ z))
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
  · -- The compact cover contributes finitely many positive local drop constants.
    have hcMem : c ∈ vals := Finset.min'_mem vals hValsNonempty
    rcases Finset.mem_insert.mp hcMem with hcOne | hcImage
    · rw [hcOne]
      norm_num
    · rcases Finset.mem_image.mp hcImage with ⟨z, hz, hEq⟩
      rw [← hEq]
      exact hηPos z
  · intro k hRestart hGradLower
    have hxkLevel : method.x k ∈ LevelSet :=
      restartWeightedCG_x_mem_lowerLevelSetOn_univ hRestartCG k
    have hxkKε : method.x k ∈ Kε := by
      refine ⟨subset_closure hxkLevel, hGradLower⟩
    have hxkCover :
        method.x k ∈ ⋃ z : Kε, ⋃ _ : z ∈ t, Metric.ball (z : Point) (ρ z) := by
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
          restartDirection_eq_negGradient hRestartCG hRestart
        _ = -gradient f (method.x k) := by rw [← method.gradient_eq k]
    have hExactOpt :
        LineSearch.profile f (method.x k) (method.d k) (method.α k) ≤
          LineSearch.profile f (method.x k) (method.d k) (τ z) :=
      (hRestartCG.exactLineSearch k hkNonzero).optimal (le_of_lt (hτPos z))
    have hAcceptedLeTrial :
        f (method.x (k + 1)) ≤
          f (method.x k + τ z • (-gradient f (method.x k))) := by
      -- Rewrite the exact-line-search comparison through the restart-direction identity.
      simpa [LineSearch.profile_apply, hRestartCG.iterate_eq k hkNonzero, hRestartDir] using
        hExactOpt
    have hTrialGap :
        f (method.x k + τ z • (-gradient f (method.x k))) ≤
          f (method.x k) - η z :=
      hTrialDecrease z (method.x k) hxkBall
    have hηLe :
        η z ≤ f (method.x k) - f (method.x (k + 1)) := by
      linarith
    exact le_trans hcLe hηLe

/-- Helper for Chapter04 Theorem 4.3.7: when no zero gradient iterate occurs and the restart
period is positive, the gradients along the restart subsequence `j ↦ j * r` tend to `0`. -/
private theorem restartGradientTendstoZero_of_noZero
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (hRestartCG : ConjugateGradientRun.RestartWeightedCG f method r w)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    (hrPos : 0 < r)
    (hLevelSetBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0))
    (hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x) :
    Tendsto (fun j : ℕ ↦ gradient f (method.x (j * r))) atTop (nhds 0) := by
  have hGapTendsto :
      Tendsto (fun k : ℕ ↦ f (method.x k) - f (method.x (k + 1))) atTop (nhds 0) :=
    objectiveGap_tendstoZero_of_noZero hRestartCG hNoZero hLevelSetBounded hC1
  have hNormTendsto :
      Tendsto (fun j : ℕ ↦ ‖gradient f (method.x (j * r))‖) atTop (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    rcases
        restartStep_uniformObjectiveDrop
          hRestartCG hLevelSetBounded hC1 hε with
      ⟨c, hcPos, hDrop⟩
    rcases Metric.tendsto_atTop.1 hGapTendsto c hcPos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro j hj
    have hjMulGe : N ≤ j * r := by
      have hOneLe : 1 ≤ r := Nat.succ_le_of_lt hrPos
      calc
        N ≤ j := hj
        _ ≤ j * r := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left j hOneLe
    have hGapAbs :
        |f (method.x (j * r)) - f (method.x (j * r + 1))| < c := by
      simpa [Real.dist_eq] using hN (j * r) hjMulGe
    have hGapLt :
        f (method.x (j * r)) - f (method.x (j * r + 1)) < c :=
      (abs_lt.mp hGapAbs).2
    by_contra hNotSmall
    have hNormLower : ε ≤ ‖gradient f (method.x (j * r))‖ := by
      by_contra hNormLt
      exact hNotSmall (by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hNormLt)
    have hGapGe :
        c ≤ f (method.x (j * r)) - f (method.x (j * r + 1)) := by
      have hRestart : r ∣ j * r := by
        exact dvd_mul_left r j
      exact hDrop (j * r) hRestart hNormLower
    exact (not_lt_of_ge hGapGe hGapLt).elim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hNormTendsto

/-- Helper for Chapter04 Theorem 4.3.7: every convergent restart subsequence limit of a
restart conjugate-gradient run is stationary once the restart-stage gradients tend to `0`. -/
private theorem restartSubseqClusterPoint_stationary
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (h : ConjugateGradientRun.HasSourceRestartRateAssumptions method r w)
    (hNoZero : ∀ k : ℕ, method.g k ≠ 0)
    {y : Point} {χ : ℕ → ℕ}
    (hχ : StrictMono χ)
    (hχTendsto : Tendsto (fun j : ℕ ↦ method.x (χ j * r)) atTop (nhds y)) :
    IsStationaryPoint f y := by
  have hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x := by
    intro x hx
    let _ := hx
    exact (h.contDiff.of_le (by norm_num)).contDiffAt
  have hC2 : ContDiff ℝ 2 f := h.contDiff.of_le (by norm_num)
  have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0) := by
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        h.exists_lower_hessianOn_univ
  have hRestartGrad :
      Tendsto (fun j : ℕ ↦ gradient f (method.x (j * r))) atTop (nhds 0) :=
    restartGradientTendstoZero_of_noZero
      h.toRestartWeightedCG hNoZero
      h.restartPeriod_pos
      hLevelSetBounded hC1
  have hyMem :
      y ∈ closure (lowerLevelSetOn Set.univ f method.x0) := by
    -- Every restart subsequence term stays in the anchored lower level set, so its limit lies in
    -- the closure.
    have hClosed :
        IsClosed (closure (lowerLevelSetOn Set.univ f method.x0)) :=
      isClosed_closure
    refine hClosed.mem_of_tendsto hχTendsto ?_
    refine Filter.Eventually.of_forall ?_
    intro j
    exact subset_closure
      (restartWeightedCG_x_mem_lowerLevelSetOn_univ h.toRestartWeightedCG (χ j * r))
  have hGradAtY : ContinuousAt (gradient f) y :=
    ConjugateGradientRun.CrowderWolfe.continuousAt_gradient_of_contDiffAt
      f (hC1 y hyMem)
  have hGradLimit :
      Tendsto (fun j : ℕ ↦ gradient f (method.x (χ j * r))) atTop (nhds (gradient f y)) := by
    -- Continuity of the gradient transports the restart-subsequence limit through `gradient`.
    exact hGradAtY.tendsto.comp hχTendsto
  have hGradSubseq :
      Tendsto (fun j : ℕ ↦ gradient f (method.x (χ j * r))) atTop (nhds 0) := by
    -- Compose the restart-stage gradient decay with the extracted restart subsequence.
    exact hRestartGrad.comp hχ.tendsto_atTop
  rw [isStationaryPoint_iff]
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique hGradLimit hGradSubseq
  · exact (hC1 y hyMem).differentiableAt_one

/-- Helper for Chapter04 Theorem 4.3.7: one convergent restart subsequence already identifies
the limit of the full objective sequence by monotonicity and continuity. -/
private theorem objectiveTendsto_of_restartClusterPoint
    {f : Point → ℝ} {method : ConjugateGradientRun Point f} {r : ℕ}
    (h : ConjugateGradientRun.HasSourceRestartRateAssumptions method r w)
    {xStar : Point} {χ : ℕ → ℕ}
    (hχ : StrictMono χ)
    (hχTendsto : Tendsto (fun j : ℕ ↦ method.x (χ j * r)) atTop (nhds xStar)) :
    Tendsto (fun k : ℕ ↦ f (method.x k)) atTop (nhds (f xStar)) := by
  have hC1 : ∀ x ∈ closure (lowerLevelSetOn Set.univ f method.x0), ContDiffAt ℝ 1 f x := by
    intro x hx
    let _ := hx
    exact (h.contDiff.of_le (by norm_num)).contDiffAt
  have hC2 : ContDiff ℝ 2 f := h.contDiff.of_le (by norm_num)
  have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0) := by
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        h.exists_lower_hessianOn_univ
  have hAntitone : Antitone (fun k : ℕ ↦ f (method.x k)) := by
    intro a b hab
    induction hab with
    | refl =>
        rfl
    | @step b hab ih =>
        have hStep :
            f (method.x (b + 1)) ≤ f (method.x b) := by
          by_cases hb : method.g b = 0
          · -- Stationary continuation freezes the objective after termination.
            have hEq : method.x (b + 1) = method.x b :=
              h.toRestartWeightedCG.stationaryContinuation b hb
            simp [hEq]
          · -- Exact line search compares the accepted step with the zero trial step.
            have hOptimal :
                LineSearch.profile f (method.x b) (method.d b) (method.α b) ≤
                  LineSearch.profile f (method.x b) (method.d b) 0 :=
              (h.toRestartWeightedCG.exactLineSearch b hb).optimal (by simp)
            simpa [LineSearch.profile_apply, LineSearch.profile_zero,
              h.toRestartWeightedCG.iterate_eq b hb] using hOptimal
        exact le_trans hStep ih
  have hRangeBddBelow : BddBelow (Set.range fun k : ℕ ↦ f (method.x k)) := by
    have hImageBddBelow :
        BddBelow (f '' lowerLevelSetOn Set.univ f method.x0) :=
      ConjugateGradientRun.CrowderWolfe.objective_bddBelow_image_lowerLevelSet
        f method hLevelSetBounded hC1
    -- Every iterate stays in the anchored lower level set.
    refine hImageBddBelow.mono ?_
    rintro y ⟨k, rfl⟩
    exact ⟨method.x k, h.iteratesMem k, rfl⟩
  rcases tendsto_atTop_of_antitone hAntitone with hObjAtBot | ⟨l, hObjTendsto⟩
  · rcases hRangeBddBelow with ⟨m, hm⟩
    rw [tendsto_atTop_atBot] at hObjAtBot
    rcases hObjAtBot (m - 1) with ⟨N, hN⟩
    have hmN : m ≤ f (method.x N) := hm ⟨N, rfl⟩
    have hleN : f (method.x N) ≤ m - 1 := hN N le_rfl
    linarith
  · have hxStarCont : ContinuousAt f xStar :=
      ((show ContDiffAt ℝ 1 f xStar from (h.contDiff.of_le (by norm_num)).contDiffAt)).continuousAt
    have hRestartObj :
        Tendsto (fun j : ℕ ↦ f (method.x (χ j * r))) atTop (nhds (f xStar)) := by
      -- Continuity identifies the restart-subsequence objective limit with `f xStar`.
      exact hxStarCont.tendsto.comp hχTendsto
    have hrPos : 0 < r := h.restartPeriod_pos
    have hRestartStrict : StrictMono (fun j : ℕ ↦ χ j * r) := by
      intro i j hij
      exact Nat.mul_lt_mul_of_pos_right (hχ hij) hrPos
    have hObjSubseq :
        Tendsto (fun j : ℕ ↦ f (method.x (χ j * r))) atTop (nhds l) := by
      -- Any subsequence of the convergent objective sequence shares the same limit.
      exact hObjTendsto.comp hRestartStrict.tendsto_atTop
    have hlEq : l = f xStar :=
      tendsto_nhds_unique hObjSubseq hRestartObj
    simpa [hlEq] using hObjTendsto

/-- Chapter 4.3.7 restart conjugate-gradient source point package: under the standing restart
hypotheses, `xStar` is the source limit point together with the stationary/global-minimizer data
and the full-sequence convergence `method.x → xStar` used by both rate clauses. -/
structure HasRestartRatePoint {f : Point → ℝ}
    (method : ConjugateGradientRun Point f) (r : ℕ) (w : ℝ) (xStar : Point) extends
    HasSourceRestartRateAssumptions method r w where
  stationary : IsStationaryPoint f xStar
  isMinOn : IsMinOn f Set.univ xStar
  uniqueMinimizer : ∀ y : Point, IsMinOn f Set.univ y → y = xStar
  tendsto : Tendsto method.x atTop (nhds xStar)

/-- Helper for Chapter04 Theorem 4.3.7: once every convergent subsequence limit of the restart
conjugate-gradient run is known to be stationary, compactness and strong convexity upgrade that
cluster-point information to the full source point package `HasRestartRatePoint`. -/
private theorem hasRestartRatePoint_of_stationaryClusterPoints
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    (h : ConjugateGradientRun.HasSourceRestartRateAssumptions method r w)
    (hStationaryCluster :
      ∀ {y : Point} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (method.x ∘ φ) atTop (nhds y) →
        IsStationaryPoint f y) :
    ∃ xStar : Point, ConjugateGradientRun.HasRestartRatePoint method r w xStar := by
  have hC2 : ContDiff ℝ 2 f := h.contDiff.of_le (by norm_num)
  have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0) := by
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (by simp)
        isOpen_univ
        (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
        (by simpa using hC2.contDiffOn)
        h.exists_lower_hessianOn_univ
  let K : Set Point := closure (lowerLevelSetOn Set.univ f method.x0)
  have hKCompact : IsCompact K := hLevelSetBounded.isCompact_closure
  have hIterateMemK : ∀ k : ℕ, method.x k ∈ K := by
    intro k
    exact subset_closure (h.iteratesMem k)
  rcases hKCompact.tendsto_subseq hIterateMemK with ⟨xStar, _hxStarK, φ, hφStrict, hφTendsto⟩
  have hStationary : IsStationaryPoint f xStar :=
    hStationaryCluster hφStrict hφTendsto
  rcases
      restartStationaryPoint_isUniqueGlobalMinimizer
        h.toHasRestartRateCoreAssumptions hStationary with
    ⟨_hxStarLevel, hMin, hUnique⟩
  have hClusterEq :
      ∀ {y : Point} {ψ : ℕ → ℕ},
        StrictMono ψ → Tendsto (method.x ∘ ψ) atTop (nhds y) → y = xStar := by
    intro y ψ hψ hψTendsto
    have hyStationary : IsStationaryPoint f y :=
      hStationaryCluster hψ hψTendsto
    have hyMin : IsMinOn f Set.univ y :=
      (restartStationaryPoint_isUniqueGlobalMinimizer
        h.toHasRestartRateCoreAssumptions hyStationary).2.1
    exact hUnique y hyMin
  have hTendsto : Tendsto method.x atTop (nhds xStar) :=
    restartCore_tendsto_of_uniqueClusterPoint
      h.toHasRestartRateCoreAssumptions h.iteratesMem hClusterEq
  exact ⟨xStar, ⟨h, hStationary, hMin, hUnique, hTendsto⟩⟩

/-- The restart conjugate-gradient source point from Theorem 4.3.7 is available existentially from
the standing restart assumptions alone. Statement stage keeps this as a `Prop`-valued existence
claim rather than extracting a non-`Prop` witness from deferred proof debt. -/
private theorem weightedCGRestart_hasRatePoint
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    (h : ConjugateGradientRun.HasSourceRestartRateAssumptions method r w) :
    ∃ xStar : Point, ConjugateGradientRun.HasRestartRatePoint method r w xStar := by
  by_cases hZero : ∃ k : ℕ, method.g k = 0
  · rcases hZero with ⟨k, hk⟩
    let xStar : Point := method.x k
    have hTailConst :
        ∀ t : ℕ, k ≤ t → method.x t = xStar := by
      intro t ht
      exact method.x_eq_of_gradient_eq_zero h.toRestartWeightedCG.stationaryContinuation hk ht
    have hStationary : IsStationaryPoint f xStar := by
      simpa [xStar] using method.isStationaryPoint_of_gradient_eq_zero hk
    rcases
        restartStationaryPoint_isUniqueGlobalMinimizer
          h.toHasRestartRateCoreAssumptions hStationary with
      ⟨_hxStarLevel, hMin, hUnique⟩
    have hTendsto : Tendsto method.x atTop (nhds xStar) := by
      -- The run is eventually constant after the first zero gradient iterate.
      have hEventuallyEq : method.x =ᶠ[atTop] fun _ : ℕ ↦ xStar := by
        refine Filter.eventually_atTop.2 ⟨k, ?_⟩
        intro t ht
        exact hTailConst t ht
      exact tendsto_const_nhds.congr' hEventuallyEq.symm
    refine ⟨xStar, ?_⟩
    exact ⟨h, hStationary, hMin, hUnique, hTendsto⟩
  · have hNoZero : ∀ k : ℕ, method.g k ≠ 0 := by
      intro k hk
      exact hZero ⟨k, hk⟩
    have hC2 : ContDiff ℝ 2 f := h.contDiff.of_le (by norm_num)
    have hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0) := by
      exact
        lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
          (by simp)
          isOpen_univ
          (by simpa using (convex_univ : Convex ℝ (Set.univ : Set Point)))
          (by simpa using hC2.contDiffOn)
          h.exists_lower_hessianOn_univ
    have hRestartMemClosure :
        ∀ j : ℕ, method.x (j * r) ∈ closure (lowerLevelSetOn Set.univ f method.x0) := by
      intro j
      exact subset_closure (h.iteratesMem (j * r))
    rcases hLevelSetBounded.isCompact_closure.tendsto_subseq hRestartMemClosure with
      ⟨xStar, _hxStarClosure, χ, hχStrict, hχTendstoRaw⟩
    have hχTendsto :
        Tendsto (fun j : ℕ ↦ method.x (χ j * r)) atTop (nhds xStar) := by
      -- Rewrite the compactness subsequence output into the explicit restart-subsequence shape.
      convert hχTendstoRaw using 1
      funext j
      rfl
    have hStationary : IsStationaryPoint f xStar :=
      restartSubseqClusterPoint_stationary h hNoZero hχStrict hχTendsto
    rcases
        restartStationaryPoint_isUniqueGlobalMinimizer
          h.toHasRestartRateCoreAssumptions hStationary with
      ⟨_hxStarLevel, hMin, hUnique⟩
    have hObjTendsto :
        Tendsto (fun k : ℕ ↦ f (method.x k)) atTop (nhds (f xStar)) :=
      objectiveTendsto_of_restartClusterPoint h hχStrict hχTendsto
    have hClusterEq :
        ∀ {y : Point} {φ : ℕ → ℕ},
          StrictMono φ → Tendsto (method.x ∘ φ) atTop (nhds y) → y = xStar := by
      intro y φ hφ hφTendsto
      have hyCont : ContinuousAt f y :=
        ((show ContDiffAt ℝ 1 f y from (h.contDiff.of_le (by norm_num)).contDiffAt)).continuousAt
      have hyObj :
          Tendsto (fun j : ℕ ↦ f (method.x (φ j))) atTop (nhds (f y)) := by
        -- Any convergent iterate subsequence transports to the objective by continuity of `f`.
        exact hyCont.tendsto.comp hφTendsto
      have hObjAlongφ :
          Tendsto (fun j : ℕ ↦ f (method.x (φ j))) atTop (nhds (f xStar)) := by
        -- The full objective limit persists along every iterate subsequence.
        exact hObjTendsto.comp hφ.tendsto_atTop
      have hyValue : f y = f xStar :=
        tendsto_nhds_unique hyObj hObjAlongφ
      have hyMin : IsMinOn f Set.univ y := by
        rw [isMinOn_univ_iff]
        intro z
        have hxMin : f xStar ≤ f z := (isMinOn_univ_iff.mp hMin) z
        simpa [hyValue] using hxMin
      exact hUnique y hyMin
    have hTendsto : Tendsto method.x atTop (nhds xStar) :=
      restartCore_tendsto_of_uniqueClusterPoint
        h.toHasRestartRateCoreAssumptions h.iteratesMem hClusterEq
    refine ⟨xStar, ?_⟩
    exact ⟨h, hStationary, hMin, hUnique, hTendsto⟩

/-- The canonical Chapter 4 source point `x*` for a restart conjugate-gradient run is the unique
global minimizer supplied by the standing restart assumptions. -/
noncomputable def restartRatePoint {f : Point → ℝ}
    (method : ConjugateGradientRun Point f) (r : ℕ)
    (h : HasSourceRestartRateAssumptions method r w) : Point :=
  Classical.choose (weightedCGRestart_hasRatePoint f method r h)

/-- Helper for Chapter04 Theorem 4.3.7: the canonical restart conjugate-gradient source point
packages the same stationary/global-minimizer/convergence data used by the two rate estimates.
-/
lemma restartRatePoint_spec
    {f : Point → ℝ}
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    (h : ConjugateGradientRun.HasSourceRestartRateAssumptions method r w) :
    ConjugateGradientRun.HasRestartRatePoint method r w
      (ConjugateGradientRun.restartRatePoint method r h) := by
  simpa [ConjugateGradientRun.restartRatePoint] using
    (Classical.choose_spec (weightedCGRestart_hasRatePoint f method r h))


end ConjugateGradientRun

namespace ConjugateGradientRun

/-- The C³ and two-sided Hessian bounds yield the local hypotheses of the
restart estimate. This also includes trajectories that stop at a stationary point. -/
private theorem rates_of_restart {w : ℝ} (hw : |w| ≤ 1)
    {f : Point → ℝ} (method : ConjugateGradientRun Point f) (r : ℕ)
    (h : HasRestartRateAssumptions method r w) :
    let z := restartRatePoint method r h.toHasSourceRestartRateAssumptions
    RestartNStepQuadraticRate method.x r n z ∧
    (fderiv ℝ (hessianAt f) z = 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ᶠ k in atTop, ‖method.x (k / r * r) - z‖ ^ 2 ≤ A * ‖method.x k - z‖ ^ 2) →
      RestartNStepSuperquadraticRate method.x n z) := by
  let z := restartRatePoint method r h.toHasSourceRestartRateAssumptions
  have hz := restartRatePoint_spec method r h.toHasSourceRestartRateAssumptions
  have ha : Tendsto method.x atTop (nhds z) := hz.tendsto
  by_cases hzero : ∃ i, method.g i = 0
  · obtain ⟨i, hi⟩ := hzero
    have htail (k) (hk : i ≤ k) := method.x_eq_of_gradient_eq_zero
      h.stationaryContinuation hi hk
    have he : z = method.x i := tendsto_nhds_unique_of_eventuallyEq ha
      tendsto_const_nhds (by filter_upwards [eventually_ge_atTop i] with k hk using htail k hk)
    constructor
    case right =>
      intro _ _ _ _
      apply (isBigOAndIsLittleO_of_eventuallyEq_zero ?_).2
      filter_upwards [eventually_ge_atTop i] with k hk
      change method.x (k + n) - z = 0
      rw [he, htail _ (hk.trans (Nat.le_add_right _ _)), sub_self]
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop i] with k hk
    have hik := hk.trans ((Nat.le_mul_of_pos_right k h.restartPeriod_pos).trans
      (Nat.le_add_right _ n))
    change ‖method.x (k * r + n) - z‖ ≤ _
    simp [he, htail _ hik]
  have hnz : ∀ i, method.g i ≠ 0 := fun i hi => hzero ⟨i, hi⟩
  have hC2 : ContDiff ℝ 2 f := h.contDiff.of_le (by norm_num)
  have hC : ContDiffAt ℝ 2 (gradient f) z := by
    have hd : ContDiff ℝ 2 (fderiv ℝ f) := h.contDiff.fderiv_right (by norm_num)
    exact ((InnerProductSpace.toDual ℝ Point).symm.contDiff.comp hd).contDiffAt
  have hstat : IsStationaryPoint f z := hz.stationary
  have hgz := ((isStationaryPoint_iff _ _).mp hstat).1
  obtain ⟨m, hm, hlow⟩ := h.exists_lower_hessianOn_univ
  obtain ⟨M, hM, hupp⟩ := h.exists_upper_hessianOn_univ
  have hp (v : Point) : m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient f) z v) v := by
    rw [real_inner_comm]
    change m * ‖v‖ ^ 2 ≤ hessianQuadraticAt f z v
    rw [hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt hC2.contDiffAt]
    exact hlow z (Set.mem_univ _) v
  have hmon : Antitone (fun i => f (method.x i)) := by
    apply antitone_nat_of_succ_le
    intro i
    have hopt : LineSearch.profile f (method.x i) (method.d i) (method.α i) ≤
        LineSearch.profile f (method.x i) (method.d i) 0 :=
      (h.exactLineSearch i (hnz i)).optimal (by simp)
    simpa [LineSearch.profile_apply, LineSearch.profile_zero,
      h.iterate_eq i (hnz i)] using hopt
  have hb (i j : ℕ) (hij : i ≤ j) :
      ‖method.x j - z‖ ^ 2 ≤ M / m * ‖method.x i - z‖ ^ 2 := by
    have hl := stationaryValue_lowerBound_onUniv f hC2 m hlow (y := method.x j) hm hstat
    have hu := stationaryValue_upperBound_onUniv f hC2 M hupp (y := method.x i) hm hlow hstat
    rw [dist_eq_norm] at hl hu
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    have hf : f (method.x j) ≤ f (method.x i) := hmon hij
    linarith
  have hdim : Module.finrank ℝ Point ≤ n := by simp [ConjugateGradientPoint]
  have hsym : ∀ x y, inner ℝ (fderiv ℝ (gradient f) z x) y =
      inner ℝ x (fderiv ℝ (gradient f) z y) :=
    hessianAt_toLinearMap_isSymmetric_of_contDiffAt hC2.contDiffAt
  have hnzg : ∀ i, gradient f (method.x i) ≠ 0 := by simpa only [method.gradient_eq] using hnz
  have hstep := fun i => h.iterate_eq i (hnz i)
  have hort (i : ℕ) : inner ℝ (gradient f (method.x (i + 1))) (method.d i) = 0 := by
    rw [method.gradient_eq]
    apply restartWeightedCGInnerNextGradientDirection_eq_zero h.toRestartWeightedCG (hnz i)
    rw [IsDescentDirectionAt, method.gradient_eq,
      restartWeightedCGInnerGradientDirection_eq_negSq h.toRestartWeightedCG i (hnz i)]
    exact neg_neg_of_pos (pow_pos (norm_pos_iff.mpr (hnz i)) _)
  have hstart (k : ℕ) : method.d (k * r) = -gradient f (method.x (k * r)) := by
    rw [method.gradient_eq, h.periodicRestart]
  have hdir (k i : ℕ) (hi : i + 1 < n) : method.d (k * r + (i + 1)) =
      NonlinearCG.direction w (gradient f (method.x (k * r + i))) (method.d (k * r + i))
        (gradient f (method.x (k * r + (i + 1)))) := by
    rw [method.gradient_eq, method.gradient_eq]
    exact restartAlignedBlockUsesCandidateRecurrence h hnz (q := k) hi
  have hb' := div_nonneg hM.le hm.le
  refine ⟨NonlinearCG.restart_quadratic hdim h.restartPeriod_pos hw hC hgz hm hp hsym
    hb' hb ha hnzg hstep hort hstart hdir, ?_⟩
  intro hflat A hA hcycle
  exact NonlinearCG.all_indices_of_restart_littleO h.restartPeriod_pos hA hb' hb hcycle
    (NonlinearCG.restart_littleO hdim h.restartPeriod_pos hw hC hgz hm hp hsym hb' hb
      ((NonlinearCG.flat_error hC hgz hflat).comp_tendsto ha)
      ha hnzg hstep hort hstart hdir)

/-- The quadratic conclusion at restart indices requires no phase comparison or
vanishing third derivative. -/
theorem quadraticRate_of_restart {w : ℝ} (hw : |w| ≤ 1)
    {f : Point → ℝ} (method : ConjugateGradientRun Point f) (r : ℕ)
    (h : HasRestartRateAssumptions method r w) :
    RestartNStepQuadraticRate method.x r n (restartRatePoint method r h.toHasSourceRestartRateAssumptions) :=
  (method.rates_of_restart hw r h).1

/-- A sufficient-condition version of the separate remark (4.3.43).
The Hessian is flat to first order at the solution and the error at each index
is comparable to the error at the start of its cycle. -/
theorem superquadraticRate_of_flatHessian {w : ℝ} (hw : |w| ≤ 1)
    {f : Point → ℝ} (method : ConjugateGradientRun Point f) (r : ℕ)
    (h : HasRestartRateAssumptions method r w) :
    let z := restartRatePoint method r h.toHasSourceRestartRateAssumptions
    fderiv ℝ (hessianAt f) z = 0 → ∀ A : ℝ, 0 ≤ A →
      (∀ᶠ k in atTop, ‖method.x (k / r * r) - z‖ ^ 2 ≤ A * ‖method.x k - z‖ ^ 2) →
      RestartNStepSuperquadraticRate method.x n z :=
  (method.rates_of_restart hw r h).2

end ConjugateGradientRun

/-- Specialisation to a genuinely restarted PRP recurrence, including the reset at every
multiple of r. -/
theorem restartedPRP_nStepQuadraticRate (f : Point → ℝ)
    (method : ConjugateGradientRun Point f) (r : ℕ)
    (h : method.HasRestartRateAssumptions r 1) :
    RestartNStepQuadraticRate method.x r n
      (method.restartRatePoint r h.toHasSourceRestartRateAssumptions) :=
  method.quadraticRate_of_restart (by norm_num) r h

/-- Specialisation to the restarted Fletcher–Reeves recurrence. -/
theorem fletcherReevesRestart_nStepQuadraticRate (f : Point → ℝ)
    (method : ConjugateGradientRun Point f) (r : ℕ)
    (h : method.HasRestartRateAssumptions r 0) :
    RestartNStepQuadraticRate method.x r n
      (method.restartRatePoint r h.toHasSourceRestartRateAssumptions) :=
  method.quadraticRate_of_restart (by norm_num) r h

/-- Compatibility with the older PRP interface, which additionally enforces the
PRP recursion at the periodic resets. -/
theorem polakRibierePolyakRestart_nStepQuadraticRate
    (f : Point → ℝ) (p : PolakRibierePolyakConjugateGradientMethod n f) (r : ℕ)
    (h : PolakRibierePolyakConjugateGradientMethod.HasRestartRateAssumptions p r) :
    RestartNStepQuadraticRate p.x r n
      (PolakRibierePolyakConjugateGradientMethod.restartRatePoint p r h) := by
  let run := p.toConjugateGradientRun
  have hs : run.RestartWeightedCG f r 1 := by
    refine ⟨h.restartPeriod_pos, h.stationaryContinuation, p.exactLineSearch,
      p.iterate_eq, h.periodicRestart, ?_, ?_⟩
    · intro i hi hnext _ hascent
      have he := p.direction_eq i hi hnext
      rw [p.beta_eq i hi hnext, ← ConjugateGradientRun.weightedCandidate_one] at he
      have hC2 : ContDiff ℝ 2 f := h.contDiff.of_le (by norm_num)
      have hneg := prpInnerGradientDirection_eq_neg_sq f hC2 p h.stationaryContinuation
        (i + 1) hnext
      have hpos : 0 < inner ℝ (p.g (i + 1)) (p.d (i + 1)) := by
        rw [he]
        simpa [run, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hascent
      linarith [sq_nonneg ‖p.g (i + 1)‖]
    · intro i hi hnext _ _
      rw [ConjugateGradientRun.weightedCandidate_one]
      simpa only [p.beta_eq i hi hnext] using p.direction_eq i hi hnext
  have h1 : run.HasRestartRateAssumptions r 1 :=
    ⟨⟨h.toHasRestartRateCoreAssumptions, hs⟩, h.nStepWindow_le_restartPeriod⟩
  have ht := (prpRestartRatePoint_spec p r h).2.2.1
  have ht' := (run.restartRatePoint_spec r h1.toHasSourceRestartRateAssumptions).tendsto
  rw [tendsto_nhds_unique ht ht']
  exact restartedPRP_nStepQuadraticRate f run r h1

/-- sun_yuan_otm_ch04_theorem_4_3_7_0213
Sun and Yuan, Theorem 4.3.7, equation (4.3.42). Both PRP and FR have an n-step
quadratic rate measured from restart indices, with exact line search and n ≤ r.
Equation (4.3.43) is a separate statement about every index. -/
theorem sun_yuan_otm_ch04_theorem_4_3_7_0213 (f : Point → ℝ) :
    (∀ (method : ConjugateGradientRun Point f) (r : ℕ)
        (h : method.HasRestartRateAssumptions r 1),
      RestartNStepQuadraticRate method.x r n
        (method.restartRatePoint r h.toHasSourceRestartRateAssumptions)) ∧
    (∀ (method : ConjugateGradientRun Point f) (r : ℕ)
        (h : method.HasRestartRateAssumptions r 0),
      RestartNStepQuadraticRate method.x r n
        (method.restartRatePoint r h.toHasSourceRestartRateAssumptions)) :=
  ⟨restartedPRP_nStepQuadraticRate f, fletcherReevesRestart_nStepQuadraticRate f⟩

end
