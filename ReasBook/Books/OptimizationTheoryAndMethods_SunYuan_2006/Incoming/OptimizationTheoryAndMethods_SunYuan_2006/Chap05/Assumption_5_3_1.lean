/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_3_1
import Mathlib.Tactic.Recall

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-027-L129
recall _root_.HasQuasiNewtonGlobalConvergenceAssumptions.hessian_positive_definite_on_levelSet {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    ∀ x ∈ quasiNewtonLevelSet f x0, ∀ u : Point, u ≠ 0 →
      0 < (iteratedFDeriv ℝ 2 f x) ![u, u]

-- S-027-L136
recall _root_.HasQuasiNewtonGlobalConvergenceAssumptions.exists_strongConvexOn_levelSet {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0) :
    ∃ m > 0, StrongConvexOn (quasiNewtonLevelSet f x0) m f

-- S-027-L154
recall _root_.HasQuasiNewtonGlobalConvergenceAssumptions.minimizerOnLevelSet_unique {D : Set Point} {f : Point → ℝ} {x0 xStar yStar : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0)
    (hxMin : IsMinOn f (quasiNewtonLevelSet f x0) xStar)
    (hyMin : IsMinOn f (quasiNewtonLevelSet f x0) yStar) :
    xStar = yStar

-- S-027-L163
recall _root_.HasQuasiNewtonGlobalConvergenceAssumptions.existsUniqueMinimizerOnLevelSet {D : Set Point} {f : Point → ℝ} {x0 : Point}
    (h : HasQuasiNewtonGlobalConvergenceAssumptions D f x0)
    (h_attains : ∃ xStar : Point, IsMinOn f (quasiNewtonLevelSet f x0) xStar) :
    ∃! xStar : Point,
      IsMinOn f (quasiNewtonLevelSet f x0) xStar
