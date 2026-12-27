/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace Ideal

open Module
open scoped nonZeroDivisors

universe u v w

variable (R : Type u) (K : Type v) (L : Type w)
variable [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]

noncomputable def discriminant (R : Type u) (K : Type v) (L : Type w) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] : Ideal R :=
  span {r : R | ∃ b : Basis (Fin (finrank K L)) K L,
    (∀ i, IsIntegral R (b i)) ∧ algebraMap R K r = Algebra.discr K b}

theorem discriminant_def :
    discriminant R K L = span {r : R | ∃ b : Basis (Fin (finrank K L)) K L,
      (∀ i, IsIntegral R (b i)) ∧ algebraMap R K r = Algebra.discr K b} :=
  rfl

theorem discriminant_le_iff (I : Ideal R) :
    discriminant R K L ≤ I ↔
      ∀ b : Basis (Fin (finrank K L)) K L, (∀ i, IsIntegral R (b i)) →
        ∃ r ∈ I, algebraMap R K r = Algebra.discr K b := by
  constructor
  · intro h b hb
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral (K := K) hb)
    exact ⟨a, h (Ideal.subset_span ⟨b, hb, ha⟩), ha⟩
  · intro h
    apply Ideal.span_le.mpr
    rintro a ⟨b, hb, ha⟩
    obtain ⟨r, hr, he⟩ := h b hb
    exact (IsFractionRing.injective R K (ha.trans he.symm)).symm ▸ hr

theorem discriminant_ne_bot [Algebra.IsSeparable K L] : discriminant R K L ≠ ⊥ :=
  by
    classical
    let b := Module.finBasis K L
    choose m hm using fun i ↦ IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors R) (b i) (Algebra.IsIntegral.isIntegral (R := K) (b i))
    let u (i) : Kˣ := (IsLocalization.map_units K (m i)).unit
    let c := b.unitsSMul u
    have hc (i) : IsIntegral R (c i) := by
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, show (u i : K) = algebraMap R K (m i) from
        IsUnit.unit_spec _, IsScalarTower.algebraMap_smul K]
      exact hm i
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral (K := K) hc)
    intro h
    have ham : a ∈ discriminant R K L := Ideal.subset_span ⟨c, hc, ha⟩
    rw [h, Ideal.mem_bot] at ham
    exact Algebra.discr_not_zero_of_basis K c (by rw [← ha, ham, map_zero])

end Ideal
