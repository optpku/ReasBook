/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10
import Mathlib.Tactic.Recall

open SunYuan1410

-- S-113-L62
recall _root_.exercise1410Objective_eq
    (eps : ℝ) (x : V) :
    exercise1410Objective eps x =
      max
        (1 + x 0 - (x 1) ^ (2 : ℕ))
        (1 - x 0 + (1 + eps) * (x 1) ^ (2 : ℕ))

-- S-113-L66
recall _root_.exercise1410Objective_zero (eps : ℝ) :
    exercise1410Objective eps (0 : V) = 1

-- S-113-L92
recall _root_.exercise1410Objective_eq_outerMax_smoothMap
    (eps : ℝ) (x : V) :
    exercise1410Objective eps x =
      exercise1410OuterMax (exercise1410SmoothMap eps x)

-- S-113-L99
recall _root_.exercise1410SmoothMap_contDiff (eps : ℝ) :
    ContDiff ℝ 1 (exercise1410SmoothMap eps)

-- S-113-L100
recall _root_.exercise1410OuterMax_convex :
    ConvexOn ℝ Set.univ exercise1410OuterMax

-- S-113-L114
recall _root_.exercise1410JacobianTranspose_eq
    (eps : ℝ) (x : V) :
    compositeNonsmoothJacobianTranspose (exercise1410SmoothMap eps) x =
      !![(1 : ℝ), -1; -(2 * x 1), 2 * (1 + eps) * x 1]

-- S-113-L141
recall _root_.exercise1410LinftyNorm_eq (d : V) :
    ‖d.ofLp‖∞ = max ‖d 0‖ ‖d 1‖

-- S-113-L168
-- The initial multiplier is free in Algorithm 14.7.1. This choice produces
-- a live, zero-tolerance run with the rate observed in Exercise 14.10.
recall _root_.exercise1410_liveRun {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (he : ε ≤ 1/32) (hd : δ ≤ 1/256) :
    ∃ run : Exercise1410Run ε δ,
      run.toMethod.epsilon = 0 ∧
      run.toMethod.initialMultiplier = !₂[2/δ, 0] ∧
      (∀ k, 1 ≤ k → run.toMethod.continuesAt k) ∧
      rLinearConvergenceTo (fun k => run.toMethod (k+1)) (0 : V) ∧
      ¬ rSuperlinearConvergenceTo (fun k => run.toMethod (k+1)) (0 : V) ∧
      1/2 ≤ rRate 1 (fun k => run.toMethod (k+1)) (0 : V) ∧
      rRate 1 (fun k => run.toMethod (k+1)) (0 : V) ≤ 1-ε/64
