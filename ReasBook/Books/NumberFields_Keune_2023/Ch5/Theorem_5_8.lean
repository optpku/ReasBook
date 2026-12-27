/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import NumberFields_Keune_2023.Ch5.Definition_5_7

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe u

theorem ZLattice.exists_ne_zero_mem_of_covolume_mul_two_pow_lt_measure {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {s : Set E} (hs : MeasurableSet s) (hSymm : Set.IsSymmetric s)
    (hConv : Convex ℝ s)
    (hVol : ENNReal.ofReal (ZLattice.covolume L μ) * (2 : ℝ≥0∞) ^ Module.finrank ℝ E < μ s) :
    ∃ x : L, x ≠ 0 ∧ (x : E) ∈ s := by
  letI : Countable ↥L.toAddSubgroup := show Countable ↥L from inferInstance
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b μ
  have hfinite : μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF, Measure.real,
    ENNReal.ofReal_toReal hfinite] at hVol
  exact MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := L.toAddSubgroup) hF (fun _ hx => hSymm hx) hConv hVol

theorem ZLattice.exists_ne_zero_mem_of_covolume_mul_two_pow_le_measure {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {s : Set E} (hs : MeasurableSet s)
    (hSymm : Set.IsSymmetric s) (hConv : Convex ℝ s) (hCompact : IsCompact s)
    (hVol : ENNReal.ofReal (ZLattice.covolume L μ) * (2 : ℝ≥0∞) ^ Module.finrank ℝ E ≤ μ s) :
    ∃ x : L, x ≠ 0 ∧ (x : E) ∈ s := by
  letI : Countable ↥L.toAddSubgroup := show Countable ↥L from inferInstance
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b μ
  have hfinite : μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hF, Measure.real,
    ENNReal.ofReal_toReal hfinite] at hVol
  letI : DiscreteTopology ↥L.toAddSubgroup := show DiscreteTopology ↥L from inferInstance
  exact MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) hF (fun _ hx => hSymm hx) hConv hCompact hVol

end
