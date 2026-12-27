/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Definition_5_7
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-! # Lemma 5.11 · Keune, *Number Fields* -/

@[expose] public section

universe u

open NumberField.InfinitePlace
open MeasureTheory Module

namespace NumberField.mixedEmbedding

noncomputable section

variable (K : Type u) [Field K] [NumberField K]

theorem norm_le_pow_div_convexBodySumFun (x : mixedSpace K) :
    mixedEmbedding.norm x ≤ (convexBodySumFun x / finrank ℚ K) ^ finrank ℚ K := by
  classical
  have hpos : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace K, (mult w : ℝ) = (finrank ℚ K : ℝ) := by
    exact_mod_cast (sum_mult_eq (K := K))
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun w : InfinitePlace K ↦ (mult w : ℝ))
    (fun w ↦ normAtPlace w x) (fun _ _ ↦ Nat.cast_nonneg _) (hsum.symm ▸ hpos)
    (fun w _ ↦ normAtPlace_nonneg w x)
  rw [hsum] at h
  simp_rw [Real.rpow_natCast] at h
  rw [← Real.rpow_natCast, ← Real.rpow_le_rpow_iff (mixedEmbedding.norm_nonneg x)
    (Real.rpow_nonneg (div_nonneg (convexBodySumFun_nonneg x) hpos.le) _) (inv_pos.mpr hpos),
    ← Real.rpow_mul (div_nonneg (convexBodySumFun_nonneg x) hpos.le),
    mul_inv_cancel₀ hpos.ne', Real.rpow_one]
  exact h

theorem norm_le_pow_div_of_mem_convexBodySum {B : ℝ} {x : mixedSpace K}
    (hx : x ∈ convexBodySum K B) :
    mixedEmbedding.norm x ≤ (B / finrank ℚ K) ^ finrank ℚ K := by
  apply (norm_le_pow_div_convexBodySumFun K x).trans
  exact pow_le_pow_left₀ (div_nonneg (convexBodySumFun_nonneg x) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)) _

theorem convexBodySum_isSymmetric (B : ℝ) : Set.IsSymmetric (convexBodySum K B) :=
  fun {_} hx ↦ convexBodySum_neg_mem K B hx

/-- The Minkowski body `convexBodySum K B` is measurable for every bound `B`, being compact; this
completes mathlib's general-bound `convexBodySum` API, which has compactness, convexity, pointwise
negation and volume but no set-level measurability lemma. -/
theorem convexBodySum_measurableSet (B : ℝ) : MeasurableSet (convexBodySum K B) :=
  (convexBodySum_compact K B).measurableSet

theorem convexBodySum_finrank_compact : IsCompact (convexBodySum K (finrank ℚ K)) :=
  convexBodySum_compact K _

theorem convexBodySum_finrank_convex : Convex ℝ (convexBodySum K (finrank ℚ K)) :=
  convexBodySum_convex K _

theorem convexBodySum_finrank_isSymmetric :
    Set.IsSymmetric (convexBodySum K (finrank ℚ K)) :=
  convexBodySum_isSymmetric K _

theorem convexBodySum_finrank_measurableSet :
    MeasurableSet (convexBodySum K (finrank ℚ K)) :=
  convexBodySum_measurableSet K _

theorem convexBodySum_finrank_norm_le_one {x : mixedSpace K}
    (hx : x ∈ convexBodySum K (finrank ℚ K)) : mixedEmbedding.norm x ≤ 1 := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simpa only [div_self hn, one_pow] using norm_le_pow_div_of_mem_convexBodySum K hx

end

end NumberField.mixedEmbedding
