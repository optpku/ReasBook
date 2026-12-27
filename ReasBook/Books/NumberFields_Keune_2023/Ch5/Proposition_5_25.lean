/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! # Proposition 5.14 · Keune, *Number Fields* -/

@[expose] public section

universe u

open MeasureTheory Module NumberField.InfinitePlace
open scoped Real NNReal ENNReal

namespace NumberField.mixedEmbedding

-- The product measure on the mixed space uses classical decidability.
open scoped Classical in

theorem convexBodySum_finrank_volume (K : Type u) [Field K] [NumberField K] :
    volume (convexBodySum K (finrank ℚ K)) =
      ENNReal.ofReal ((finrank ℚ K : ℝ) ^ (finrank ℚ K) / (finrank ℚ K).factorial *
        (2 : ℝ) ^ nrRealPlaces K * (π / 2) ^ nrComplexPlaces K) := by
  rw [convexBodySum_volume]
  have heq : ((convexBodySumFactor K : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((2 : ℝ) ^ nrRealPlaces K * (π / 2) ^ nrComplexPlaces K /
        (finrank ℚ K).factorial) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
  rw [heq, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

open scoped Classical in

theorem convexBodySum_finrank_volume_toReal (K : Type u) [Field K] [NumberField K] :
    (volume (convexBodySum K (finrank ℚ K))).toReal =
      (finrank ℚ K : ℝ) ^ (finrank ℚ K) / (finrank ℚ K).factorial *
        (2 : ℝ) ^ nrRealPlaces K * (π / 2) ^ nrComplexPlaces K := by
  rw [convexBodySum_finrank_volume, ENNReal.toReal_ofReal (by positivity)]

end NumberField.mixedEmbedding
