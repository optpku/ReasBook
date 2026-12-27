/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Proposition_5_14
public import NumberFields_Keune_2023.Ch5.Proposition_5_25
public import NumberFields_Keune_2023.Ch5.Lemma_5_19
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Corollary 5.15 · Keune, *Number Fields* -/

@[expose] public section

open MeasureTheory NumberField InfinitePlace Submodule

namespace NumberField.mixedEmbedding

open scoped Classical in
theorem exists_ne_zero_mem_zlattice_norm_le_factorial
    (K : Type*) [Field K] [NumberField K]
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ x ∈ L, x ≠ 0 ∧
      mixedEmbedding.norm x ≤
        ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
          (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
          (8 / Real.pi) ^ nrComplexPlaces K * ZLattice.covolume (E := mixedSpace K) L (volume : Measure (mixedSpace K)) := by
  let n := Module.finrank ℚ K
  let A := convexBodySum K n
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hvol : 0 < (volume A).toReal := by
    rw [show A = convexBodySum K (Module.finrank ℚ K) from rfl, convexBodySum_finrank_volume_toReal]
    change 0 < (n : ℝ)^n / (n.factorial : ℝ) * 2^nrRealPlaces K * (Real.pi / 2)^nrComplexPlaces K
    positivity
  obtain ⟨x, hx, hx0, hxle⟩ := exists_ne_zero_mem_zlattice_norm_le_of_body K A
    (convexBodySum_finrank_compact K) (convexBodySum_finrank_convex K)
    (fun _ hy ↦ convexBodySum_finrank_isSymmetric K hy) (convexBodySum_finrank_measurableSet K)
    hvol (fun _ hy ↦ convexBodySum_finrank_norm_le_one K hy) L
  refine ⟨x, hx, hx0, hxle.trans_eq ?_⟩
  rw [show A = convexBodySum K (Module.finrank ℚ K) from rfl, convexBodySum_finrank_volume_toReal]
  congr 1
  have hdim := card_add_two_mul_card_eq_rank (K := K)
  have htwo : (2 : ℝ) ^ (Module.finrank ℚ K) =
      2 ^ nrRealPlaces K * 4 ^ nrComplexPlaces K := by
    rw [← hdim, pow_add, pow_mul]
    norm_num
  rw [htwo, div_pow, div_pow]
  field_simp
  ring_nf
  all_goals norm_num [← mul_pow]

end NumberField.mixedEmbedding
