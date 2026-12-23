/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter10.ChosenPseudoInverse
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

noncomputable section

section Chapter10Definition105Extra1Multiplier

variable {n m : ℕ}

/-- The canonical Euclidean matrix action in `fletcherMultiplierEstimate1023` agrees with the
coordinate formula `WithLp.toLp 2 ((Aplus x).mulVec (gradient f x).ofLp)`. -/
theorem fletcherMultiplierEstimate1023_eq_coordinate
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fletcherMultiplierEstimate1023 f Aplus x =
      WithLp.toLp 2 ((Aplus x).mulVec (gradient f x).ofLp) := by
  rw [fletcherMultiplierEstimate1023_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

end Chapter10Definition105Extra1Multiplier
