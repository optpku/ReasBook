/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Proposition 1.36 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Module

universe u v w uι

variable {R : Type u} {K : Type v} {L : Type w}
variable [CommRing R] [IsDomain R] [Field K] [Field L]
variable [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
variable [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]
variable {ι : Type uι} [Fintype ι] [DecidableEq ι]

theorem span_basis_le_integralClosure (b : Basis ι K L) (hb_int : ∀ i, IsIntegral R (b i)) :
    Submodule.span R (Set.range b) ≤ (integralClosure R L).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hb_int i

theorem integralClosure_le_span_traceDual (b : Basis ι K L) (hb_int : ∀ i, IsIntegral R (b i)) :
    (integralClosure R L).toSubmodule ≤ Submodule.span R (Set.range b.traceDual) := by
  exact integralClosure_le_span_dualBasis b hb_int

theorem discr_smul_mem_span_of_mem_span_traceDual (b : Basis ι K L)
    (hb_int : ∀ i, IsIntegral R (b i)) {x : L}
    (hx : x ∈ Submodule.span R (Set.range b.traceDual)) :
    Algebra.discr K b • x ∈ Submodule.span R (Set.range b) := by
  have hc := Matrix.mulVec_cramer (Algebra.traceMatrix K b) fun i ↦ Algebra.trace K L (x * b i)
  have hinj : Function.Injective (Algebra.traceMatrix K b).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact Algebra.discr_isUnit_of_basis K b
  rw [← Algebra.traceMatrix_of_basis_mulVec, ← Matrix.mulVec_smul, hinj.eq_iff,
    Algebra.traceMatrix_of_basis_mulVec] at hc
  have hcoords := (b.traceDual.mem_span_iff_repr_mem R _).mp hx
  rw [b.mem_span_iff_repr_mem R]
  intro i
  apply IsIntegrallyClosed.isIntegral_iff.mp
  change IsIntegral R (b.equivFun (Algebra.discr K b • x) i)
  rw [map_smul, Algebra.discr_def, ← hc, Matrix.cramer_apply]
  apply IsIntegral.det
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · have h := hcoords j
    rw [b.traceDual_repr_apply, Algebra.traceForm_apply] at h
    exact IsIntegrallyClosed.isIntegral_iff.mpr h
  · exact Algebra.isIntegral_trace ((hb_int j).mul (hb_int k))

theorem span_traceDual_le_map_smul_inv_discr (b : Basis ι K L)
    (hb_int : ∀ i, IsIntegral R (b i)) :
    Submodule.span R (Set.range b.traceDual) ≤
      (Submodule.span R (Set.range b)).map
        ((LinearMap.mulLeft K (algebraMap K L (Algebra.discr K b)⁻¹)).restrictScalars R) := by
  intro x hx
  refine ⟨Algebra.discr K b • x, discr_smul_mem_span_of_mem_span_traceDual b hb_int hx, ?_⟩
  change algebraMap K L (Algebra.discr K b)⁻¹ * (Algebra.discr K b • x) = x
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Algebra.discr_not_zero_of_basis K b),
    map_one, one_mul]
