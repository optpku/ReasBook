/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Basic
import Mathlib.Order.Filter.Basic
import ReasLib.Analysis.Convergence.QOrder

noncomputable section

open Filter

universe u

variable {E : Type u} [NormedAddCommGroup E]

-- Semantic recall: mathlib does not provide a canonical owner for textbook `Q`-convergence
-- rates, and this file is the chapter owner reused by `Theorem_1_5_2` and
-- `Definition_1_5_extra_2`.

#check @_root_.qErrorRatio

#check @_root_.qErrorRatio_apply

#check @_root_.HasQRatioConvergenceTo

/-- The predicate `HasQRatioConvergenceTo` is proof-irrelevant. -/
instance hasQRatioConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} {α β : ℝ} :
    Subsingleton (HasQRatioConvergenceTo x xStar α β) := inferInstance

#check @_root_.hasQRatioConvergenceTo_iff

#check @_root_.HasQOrderConvergenceTo

/-- The predicate `HasQOrderConvergenceTo` is proof-irrelevant. -/
instance hasQOrderConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} {α β : ℝ} :
    Subsingleton (HasQOrderConvergenceTo x xStar α β) := inferInstance

#check @_root_.hasQOrderConvergenceTo_iff

#check @_root_.HasQOrderConvergenceTo.eventually_ne

#check @_root_.HasQOrderConvergenceTo.toHasQRatioConvergenceTo

#check @_root_.HasQOrderConvergenceTo.hasEventualRpowErrorEstimateTo

/-- Helper for Chapter01 Definition 1.5-extra-1: an eventual `α`-order error estimate bounds the
first-order `Q`-error ratio by `C * ‖x k - xStar‖^(α - 1)`. -/
lemma qErrorRatio_one_le_of_rpowErrorEstimate
    {x : ℕ → E} {xStar : E} {α C : ℝ} {k : ℕ}
    (hxk : x k ≠ xStar)
    (hestimate : ‖x (k + 1) - xStar‖ ≤ C * Real.rpow ‖x k - xStar‖ α) :
    qErrorRatio x xStar 1 k ≤ C * Real.rpow ‖x k - xStar‖ (α - 1) := by
  -- Rewrite the order-`α` estimate so that dividing by the first-order denominator is exact.
  have hnorm_pos : 0 < ‖x k - xStar‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxk)
  have hone : Real.rpow ‖x k - xStar‖ 1 = ‖x k - xStar‖ := by
    simp
  have hrpow_split :
      Real.rpow ‖x k - xStar‖ α =
        Real.rpow ‖x k - xStar‖ (α - 1) * ‖x k - xStar‖ := by
    have hrpow_add :
        Real.rpow ‖x k - xStar‖ ((α - 1) + 1) =
          Real.rpow ‖x k - xStar‖ (α - 1) * Real.rpow ‖x k - xStar‖ 1 := by
      simpa using (Real.rpow_add hnorm_pos (α - 1) 1)
    calc
      Real.rpow ‖x k - xStar‖ α = Real.rpow ‖x k - xStar‖ ((α - 1) + 1) := by
        congr 2
        linarith
      _ = Real.rpow ‖x k - xStar‖ (α - 1) * Real.rpow ‖x k - xStar‖ 1 := hrpow_add
      _ = Real.rpow ‖x k - xStar‖ (α - 1) * ‖x k - xStar‖ := by rw [hone]
  rw [qErrorRatio_apply, hone]
  have hmul :
      ‖x (k + 1) - xStar‖ ≤
        (C * Real.rpow ‖x k - xStar‖ (α - 1)) * ‖x k - xStar‖ := by
    calc
      ‖x (k + 1) - xStar‖ ≤ C * Real.rpow ‖x k - xStar‖ α := hestimate
      _ = C * (Real.rpow ‖x k - xStar‖ (α - 1) * ‖x k - xStar‖) := by rw [hrpow_split]
      _ = (C * Real.rpow ‖x k - xStar‖ (α - 1)) * ‖x k - xStar‖ := by
            simp [mul_assoc]
  -- Divide by the positive norm to obtain the desired first-order quotient bound.
  exact (div_le_iff₀ hnorm_pos).2 hmul

#check @_root_.HasQLinearConvergenceTo

#check @_root_.hasQLinearConvergenceTo_iff

#check @_root_.HasQSuperlinearConvergenceTo

/-- The predicate `HasQSuperlinearConvergenceTo` is proof-irrelevant. -/
instance hasQSuperlinearConvergenceTo_subsingleton {x : ℕ → E} {xStar : E} :
    Subsingleton (HasQSuperlinearConvergenceTo x xStar) := inferInstance

#check @_root_.hasQSuperlinearConvergenceTo_iff

#check @_root_.HasQSuperlinearConvergenceTo.toHasQRatioConvergenceTo

#check @_root_.HasQOrderConvergenceTo.hasQSuperlinearConvergenceTo

#check @_root_.HasQQuadraticConvergenceTo

#check @_root_.hasQQuadraticConvergenceTo_iff

#check @_root_.hasQSuperlinearConvergenceTo_of_hasQQuadraticConvergenceTo
