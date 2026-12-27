/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Proposition 5.4 · Keune, *Number Fields* -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe u

theorem ZLattice.exists_ne_sub_mem_of_fundamentalDomain_measure_lt {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {F s : Set E} (fund : IsAddFundamentalDomain L F μ)
    (hs : NullMeasurableSet s μ) (h : μ F < μ s) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ u - v ∈ L := by
  haveI : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  haveI : VAddInvariantMeasure L E μ :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  obtain ⟨x, y, hxy, hn⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund hs h
  obtain ⟨_, ⟨v, hv, rfl⟩, u, hu, heq⟩ := Set.not_disjoint_iff.mp hn
  change (y : E) + u = (x : E) + v at heq
  have hd : u - v = (x : E) - y := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm] using heq
  refine ⟨u, hu, v, hv, ?_, hd.symm ▸ L.sub_mem x.property y.property⟩
  intro huv
  exact hxy (Subtype.ext (by simpa [huv] using heq.symm))

theorem ZLattice.exists_ne_sub_mem_of_covolume_lt_measure {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {s : Set E} (hs : MeasurableSet s)
    (h : ENNReal.ofReal (ZLattice.covolume L μ) < μ s) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ u - v ∈ L := by
  let b := Module.Free.chooseBasis ℤ L
  have hf := ZLattice.isAddFundamentalDomain b μ
  apply ZLattice.exists_ne_sub_mem_of_fundamentalDomain_measure_lt L μ hf hs.nullMeasurableSet
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hf, Measure.real,
      ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne] at h
  exact h

/-- Finite-measure reading of the labeled covolume statement: for a measurable set `s` of finite
`μ`-measure, a real-valued volume hypothesis `ZLattice.covolume L μ < μ.real s` again yields two
distinct points of `s` differing by an element of `L`. -/
theorem ZLattice.exists_ne_sub_mem_of_covolume_lt_measureReal {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {s : Set E} (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    (h : ZLattice.covolume L μ < μ.real s) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ u - v ∈ L := by
  exact ZLattice.exists_ne_sub_mem_of_covolume_lt_measure L μ hs
    ((ENNReal.ofReal_lt_iff_lt_toReal (ZLattice.covolume_pos L μ).le hfin).mpr h)

theorem ZLattice.exists_ne_sub_mem_of_covolume_lt_volume (n : ℕ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (h : ENNReal.ofReal (ZLattice.covolume L) < volume s) :
    ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ u - v ∈ L := by
  exact ZLattice.exists_ne_sub_mem_of_covolume_lt_measure L volume hs h
