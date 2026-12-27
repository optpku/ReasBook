/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch5.Theorem_5_8
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # Proposition 5.9 · Keune, *Number Fields* -/

@[expose] public section

open MeasureTheory NumberField InfinitePlace Submodule

open scoped Pointwise ENNReal

namespace NumberField.mixedEmbedding

open scoped Classical in
theorem exists_ne_zero_mem_zlattice_norm_le_of_body
    (K : Type*) [Field K] [NumberField K]
    (A : Set (mixedSpace K)) (hcompact : IsCompact A)
    (hconvex : Convex ℝ A) (hsymm : ∀ x ∈ A, -x ∈ A)
    (hmeasure : MeasurableSet A) (hvol : 0 < (volume A).toReal)
    (hA : ∀ a ∈ A, mixedEmbedding.norm a ≤ 1)
    (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ x ∈ L, x ≠ 0 ∧
      mixedEmbedding.norm x ≤
        (2 : ℝ) ^ Module.finrank ℚ K / (volume A).toReal * ZLattice.covolume (E := mixedSpace K) L (volume : Measure (mixedSpace K)) := by
  let V := (volume A).toReal
  let D := ZLattice.covolume L (volume : Measure (mixedSpace K))
  let n := Module.finrank ℚ K
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hV : 0 < V := hvol
  have hD : 0 < D := ZLattice.covolume_pos _ _
  let C := (2 : ℝ) ^ n / V * D
  have hC : 0 < C := mul_pos (div_pos (pow_pos two_pos _) hV) hD
  let t := C ^ (n : ℝ)⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos hC _
  have htpow : t ^ n = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have hfinite : volume A ≠ ⊤ := hcompact.measure_lt_top.ne
  have hvol' : ENNReal.ofReal D * (2 : ℝ≥0∞) ^ Module.finrank ℝ (mixedSpace K) ≤
      volume (t • A) := by
    rw [Measure.addHaar_smul_of_nonneg volume ht.le, mixedEmbedding.finrank, htpow,
      ← ENNReal.ofReal_toReal hfinite]
    change ENNReal.ofReal D * 2 ^ n ≤ ENNReal.ofReal C * ENNReal.ofReal V
    rw [← ENNReal.ofReal_mul hC.le, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by simp,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hD.le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    field_simp
    norm_num
  have hsym : Set.IsSymmetric (t • A) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hsymm y hy, smul_neg t y⟩
  obtain ⟨x, hx0, hx⟩ := ZLattice.exists_ne_zero_mem_of_covolume_mul_two_pow_le_measure
    L volume (hcompact.smul t).measurableSet hsym (hconvex.smul t) (hcompact.smul t) hvol'
  obtain ⟨a, ha, he⟩ := hx
  refine ⟨x, x.property, fun hx ↦ hx0 (Subtype.ext hx), ?_⟩
  rw [← he, norm_smul, abs_of_pos ht, htpow]
  exact (mul_le_mul_of_nonneg_left (hA a ha) hC.le).trans_eq (mul_one C)

end NumberField.mixedEmbedding
