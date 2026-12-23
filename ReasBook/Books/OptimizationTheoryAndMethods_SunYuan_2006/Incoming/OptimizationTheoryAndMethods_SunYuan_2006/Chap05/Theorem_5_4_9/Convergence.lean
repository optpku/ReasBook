/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_1
import ReasLib.Analysis.Convergence.RRate

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_9/Convergence.lean
Linear convergence by a global geometric bound on the norm errors. -/
#check (@_root_.LinearlyConvergesTo.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E], (ℕ → E) → E → Prop)

#check (@_root_.linearlyConvergesTo_iff.{u} :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    _root_.LinearlyConvergesTo x xStar ↔
      ∃ C q : ℝ,
        0 ≤ C ∧
          q ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∀ k : ℕ, ‖x k - xStar‖ ≤ C * q ^ k)
