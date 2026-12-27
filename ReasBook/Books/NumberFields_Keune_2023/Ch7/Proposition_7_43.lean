/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Localization.Ideal
public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization
public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import NumberFields_Keune_2023.Ch7.Corollary_7_45_Localization

@[expose] public section

noncomputable section

open Module Matrix

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {Rₘ : Type x}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable [CommRing Rₘ] [Algebra R Rₘ]

theorem discriminant_localization (M : Submonoid R)
    [IsLocalization M Rₘ] [IsDomain Rₘ] [IsIntegrallyClosed Rₘ]
    [Algebra Rₘ K] [IsScalarTower R Rₘ K] [IsFractionRing Rₘ K]
    [Algebra Rₘ L] [IsScalarTower R Rₘ L] [IsScalarTower Rₘ K L] :
    map (algebraMap R Rₘ) (discriminant R K L) = discriminant Rₘ K L :=
by
  classical
  rw [discriminant_def, discriminant_def]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.mpr ?_
    rintro r ⟨b, hb, he⟩
    apply Ideal.mem_comap.mpr
    exact Ideal.subset_span ⟨b, fun i ↦ (hb i).tower_top, by
      rw [← IsScalarTower.algebraMap_apply, he]⟩
  · refine Ideal.span_le.mpr ?_
    rintro r ⟨b, hb, hr⟩
    choose m hm using fun i ↦
      (hb i).exists_multiple_integral_of_isLocalization M (b i)
    let u (i : Fin (finrank K L)) : Kˣ :=
      ((IsLocalization.map_units Rₘ (m i)).map (algebraMap Rₘ K)).unit
    have hu (i) : (u i : K) = algebraMap R K (m i : R) := by
      dsimp [u]
      exact (IsScalarTower.algebraMap_apply R Rₘ K _).symm
    let c := b.unitsSMul u
    have hc (i) : IsIntegral R (c i) := by
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, hu, IsScalarTower.algebraMap_smul K]
      exact hm i
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral (K := K) hc)
    have hmem : a ∈ Ideal.span {x : R | ∃ e : Basis (Fin (finrank K L)) K L,
        (∀ i, IsIntegral R (e i)) ∧ algebraMap R K x = Algebra.discr K e} :=
      Ideal.subset_span ⟨c, hc, ha⟩
    let s : M := (∏ i, m i) ^ 2
    have hdiscr : Algebra.discr K c = algebraMap R K (s : R) * Algebra.discr K b := by
      let D : Matrix (Fin (finrank K L)) (Fin (finrank K L)) K :=
        Matrix.diagonal (fun i ↦ (u i : K))
      have hfamily : (c : Fin (finrank K L) → L) = (b : Fin (finrank K L) → L) ᵥ*
          D.map (algebraMap K L) := by
        ext i
        simp [c, D, Module.Basis.unitsSMul_apply, Units.smul_def, Algebra.smul_def, Matrix.vecMul_diagonal, mul_comm]
      rw [hfamily, Algebra.discr_of_matrix_vecMul]
      simp [D, s, hu, map_pow, map_prod]
    have hlocal : r ∈ Ideal.map (algebraMap R Rₘ)
        (Ideal.span {x : R | ∃ e : Basis (Fin (finrank K L)) K L,
          (∀ i, IsIntegral R (e i)) ∧ algebraMap R K x = Algebra.discr K e}) := by
      rw [IsLocalization.mem_map_algebraMap_iff M]
      refine ⟨⟨⟨a, hmem⟩, s⟩, ?_⟩
      apply IsFractionRing.injective Rₘ K
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        hr, ha, hdiscr, mul_comm]
    exact hlocal

theorem discriminant_localization_of_dedekind (𝔭 : Ideal R) [𝔭.IsPrime]
    [IsLocalization 𝔭.primeCompl Rₘ] [IsDomain Rₘ] [IsIntegrallyClosed Rₘ]
    [Algebra Rₘ K] [IsScalarTower R Rₘ K] [IsFractionRing Rₘ K]
    [Algebra Rₘ L] [IsScalarTower R Rₘ L] [IsScalarTower Rₘ K L] :
    map (algebraMap R Rₘ) (discriminant R K L) = discriminant Rₘ K L :=
  discriminant_localization 𝔭.primeCompl

end Ideal
