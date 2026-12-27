/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Definition_10_18
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Rat

/-! # Corollary 10.22 · Keune, *Number Fields* -/

@[expose] public section

open Filter UniformSpace
open scoped Topology

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

theorem exists_isEquiv_place_of_isArchimedean {v : AbsoluteValue K ℝ} (hv : v.IsArchimedean) :
    ∃ σ : K →+* ℂ, v.IsEquiv (NumberField.place σ) :=
by
  classical
  let vq : AbsoluteValue ℚ ℝ := v.comp (algebraMap ℚ K).injective
  let ar := Rat.AbsoluteValue.real
  obtain ⟨n, _, hn⟩ := hv
  have hqa : vq.IsEquiv ar := by
    apply Rat.AbsoluteValue.equiv_real_of_unbounded
    intro hb
    have h := hb n
    change v (algebraMap ℚ K (n : ℚ)) ≤ 1 at h
    exact (not_le_of_gt hn) (by simpa using h)
  let C := UniformSpace.Completion (WithAbs v)
  let i : WithAbs v →+* C := UniformSpace.Completion.coeRingHom
  let j : K →+* C := i.comp (WithAbs.equiv v).symm.toRingHom
  let q : ℚ →+* C := j.comp (algebraMap ℚ K)
  have hi : Isometry i := UniformSpace.Completion.coe_isometry
  have hid : DenseRange i := UniformSpace.Completion.denseRange_coe
  have hA : Isometry (WithAbs.equiv ar).symm := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  have hB := hqa.symm.isEmbedding_equivWithAbs
  have hD : Isometry (WithAbs.map vq v (algebraMap ℚ K)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  have hqi : Continuous q :=
    hi.continuous.comp (hD.continuous.comp (hB.continuous.comp hA.continuous))
  have uq : UniformContinuous q := uniformContinuous_of_continuousAt_zero q hqi.continuousAt
  let rid : ℚ →+* ℝ := Rat.castHom ℝ
  have hui : IsUniformInducing rid := Rat.isUniformEmbedding_coe_real.isUniformInducing
  have hdr : DenseRange rid := Rat.denseRange_cast
  let f : ℝ →+* C := IsDenseInducing.extendRingHom hui hdr uq
  have hfc : Continuous f := (uniformContinuous_uniformly_extend hui hdr uq).continuous
  have hfq (r : ℚ) : f (r : ℝ) = q r :=
    IsDenseInducing.extend_eq (hui.isDenseInducing hdr) hqi r
  letI : Algebra ℝ C := f.toAlgebra
  letI : ContinuousSMul ℝ C := ⟨by
    change Continuous (fun p : ℝ × C => f p.1 * p.2)
    exact (hfc.comp continuous_fst).mul continuous_snd⟩
  let b := Module.finBasis ℚ K
  let S : Submodule ℝ C := Submodule.span ℝ (Set.range (fun n => j (b n)))
  letI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hS : IsClosed (S : Set C) := S.closed_of_finiteDimensional
  have hmem (x : K) : j x ∈ S := by
    rw [← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [Algebra.smul_def, map_mul]
    change q (b.repr x a) * j (b a) ∈ S
    rw [← hfq]
    exact S.smul_mem ((b.repr x a : ℚ) : ℝ) (Submodule.subset_span ⟨a, rfl⟩)
  have htop : S = ⊤ := by
    apply top_unique
    intro x _
    have hx := hid x
    have hsub : Set.range i ⊆ (S : Set C) := by
      rintro _ ⟨y, rfl⟩
      have h := hmem (WithAbs.equiv v y)
      simpa [j] using h
    exact closure_minimal hsub hS hx
  letI : FiniteDimensional ℝ C := by
    letI : FiniteDimensional ℝ (⊤ : Submodule ℝ C) := htop ▸ (inferInstance : FiniteDimensional ℝ S)
    exact FiniteDimensional.of_injective Submodule.topEquiv.symm.toLinearMap
      Submodule.topEquiv.symm.injective
  have finish (g : C →+* ℂ) (hg : Topology.IsEmbedding g) :
      ∃ σ : K →+* ℂ, v.IsEquiv (NumberField.place σ) := by
    let σ := g.comp j
    refine ⟨σ, AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun x => ?_⟩
    have hgi : Topology.IsEmbedding (fun z : WithAbs v => g (i z)) :=
      hg.comp hi.isEmbedding
    change ‖(WithAbs.equiv v).symm x‖ < 1 ↔ ‖σ x‖ < 1
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
      ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
    rw [hgi.isInducing.tendsto_nhds_iff]
    simp [Function.comp_def, σ, j, ← map_pow]
  rcases Real.nonempty_algEquiv_or C with h | h
  · obtain ⟨e⟩ := h
    let g := Complex.ofRealHom.comp e.toRingHom
    exact finish g (Complex.isometry_ofReal.isEmbedding.comp
      e.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.isEmbedding)
  · obtain ⟨e⟩ := h
    exact finish e.toRingHom
      e.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.isEmbedding

theorem exists_isEquiv_place_iff_exists_isEquiv_infinitePlace (v : AbsoluteValue K ℝ) :
    (∃ σ : K →+* ℂ, v.IsEquiv (NumberField.place σ)) ↔
      ∃ w : InfinitePlace K, v.IsEquiv w.val :=
by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨InfinitePlace.mk σ, hσ⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.embedding, ?_⟩
    change v.IsEquiv (InfinitePlace.mk w.embedding).val
    simpa only [InfinitePlace.mk_embedding] using hw

end NumberField
