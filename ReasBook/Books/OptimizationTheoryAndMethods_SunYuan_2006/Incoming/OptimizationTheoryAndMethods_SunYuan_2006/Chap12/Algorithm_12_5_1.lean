/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.Watchdog

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap12/Algorithm_12_5_1.lean
Chapter12 Algorithm 12.5.1. The watchdog method records a penalty function `Pσ`, an initial
point `x₁`, and a positive watchdog window `n̄`. Step 1 starts with standard line search and
`k = l = 1`. At each stage `k ≥ 1`, Step 2 chooses a direction `d_k`, uses the selected
line search to obtain `α_k > 0`, and forms the trial point `x_k + α_k • d_k`.
Step 3 selects relaxed search when criterion `(12.5.6)` holds and standard search otherwise.
Step 4 selects `k + 1` as the candidate index when the trial penalty is at most `Pσ (x_l)`
and selects `l` otherwise. Step 5 keeps the trial and stores the candidate index if
`k < candidateIndex + n̄`. Otherwise it resets the point to the iterate at the candidate
index and stores `k + 1`.
Step 6 stops when the recorded convergence criterion is satisfied.

The point type is `EuclideanSpace ℝ (Fin n)`. The recorded sequence `k ↦ x_k`
is accessed explicitly through `WatchdogMethod.iterateAt`.
-/
#check (_root_.WatchdogMethod.mk :
  ∀ {n : ℕ}
  (penaltyFunction : EuclideanSpace ℝ (Fin n) → ℝ)
  (lineSearch : ∀ (searchType : WatchdogLineSearchType) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    Prop)
  (relaxedCriterion : ℕ → Prop)
  (terminationCriterion : ℕ → Prop)
  (watchdogWindow : ℕ)
  (initialPoint : EuclideanSpace ℝ (Fin n))
  (iterate : ℕ → EuclideanSpace ℝ (Fin n))
  (trialIterate : ℕ → EuclideanSpace ℝ (Fin n))
  (direction : ℕ → EuclideanSpace ℝ (Fin n))
  (stepSize : ℕ → ℝ)
  (lineSearchType : ℕ → WatchdogLineSearchType)
  (watchdogIndex : ℕ → ℕ)
  (candidateWatchdogIndex : ℕ → ℕ)
  (watchdogWindow_pos : 0 < watchdogWindow)
  (iterate_one : iterate 1 = initialPoint)
  (lineSearchType_one : lineSearchType 1 = WatchdogLineSearchType.standard)
  (watchdogIndex_one : watchdogIndex 1 = 1)
  (stepSize_pos : ∀ (k : ℕ) (hk : 1 ≤ k),
    0 < stepSize k)
  (lineSearch_spec : ∀ (k : ℕ) (hk : 1 ≤ k),
    lineSearch (lineSearchType k) (iterate k) (direction k) (stepSize k))
  (trialIterate_eq : ∀ (k : ℕ) (hk : 1 ≤ k),
    trialIterate k = Watchdog.trialPoint (iterate k) (direction k) (stepSize k))
  (lineSearchType_succ_relaxed : ∀ (k : ℕ) (hk : 1 ≤ k) (hrelaxed : relaxedCriterion k),
    lineSearchType (k + 1) = WatchdogLineSearchType.relaxed)
  (lineSearchType_succ_standard : ∀ (k : ℕ) (hk : 1 ≤ k) (hstandard : ¬ relaxedCriterion k),
    lineSearchType (k + 1) = WatchdogLineSearchType.standard)
  (candidateWatchdogIndex_eq : ∀ (k : ℕ) (hk : 1 ≤ k),
    candidateWatchdogIndex k =
      Watchdog.candidateIndex
        penaltyFunction
        iterate
        (watchdogIndex k)
        k
        (trialIterate k))
  (iterate_succ_eq : ∀ (k : ℕ) (hk : 1 ≤ k),
    iterate (k + 1) =
      Watchdog.nextIterate
        iterate
        (trialIterate k)
        (candidateWatchdogIndex k)
        watchdogWindow
        k)
  (watchdogIndex_succ_eq : ∀ (k : ℕ) (hk : 1 ≤ k),
    watchdogIndex (k + 1) =
      Watchdog.nextIndex
        (candidateWatchdogIndex k)
        watchdogWindow
        k),
  WatchdogMethod n)
