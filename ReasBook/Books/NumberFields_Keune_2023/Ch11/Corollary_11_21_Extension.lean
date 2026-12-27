/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Corollary_11_21_Local
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Containment
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
lemma extension {F : Type*} [Field F] [CharZero F] (v : Valuation F ℤᵐ⁰)
    [IsDiscreteValuationRing v.valuationSubring] [Finite (ResidueField v.valuationSubring)]
    [IsAdicComplete (maximalIdeal v.valuationSubring) v.valuationSubring]
    (hv : Function.Surjective v) (K : Type*) [Field K] [Algebra F K] [FiniteDimensional F K] :
    ∃ (w : Valuation K ℤᵐ⁰) (h : v.HasExtension w),
      letI := h
      Module.Finite v.valuationSubring w.valuationSubring := by
  let A := v.valuationSubring
  letI : Algebra A K := ((algebraMap F K).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsFractionRing A F := inferInstanceAs (IsFractionRing v.integer F)
  let B := integralClosure A K
  haveI : Module.Finite A B := IsIntegralClosure.finite A F K B
  haveI : IsFractionRing B K := IsIntegralClosure.isFractionRing_of_finite_extension A F K B
  haveI hDed : IsDedekindDomain B := integralClosure.isDedekindDomain A F K
  haveI : Module.IsTorsionFree A B := by
    exact Module.isTorsionFree_iff_algebraMap_injective.mpr (fun x y h =>
      IsFractionRing.injective A F ((algebraMap F K).injective (congrArg (fun b : B => (b:K)) h)))
  haveI : IsLocalRing B := local_finite A B
  have hnf : ¬ IsField B := fun hf => IsDiscreteValuationRing.not_isField A
    (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective A B) hf)
  haveI : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hnf).out 2 0).mp hDed
  let w := (IsDiscreteValuationRing.maximalIdeal B).valuation K
  have hp : (maximalIdeal B).ramificationIdx A ≠ 0 := by
    intro he
    have h := ef A B F K
    rw [he,zero_mul] at h
    exact finrank_pos.ne h
  haveI hw : v.HasExtension w := by
    constructor
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    change v x ≤ 1 ↔ (IsDiscreteValuationRing.maximalIdeal B).valuation K (algebraMap F K x) ≤ 1
    rw [power A B F K,canonical v hv,pow_le_one_iff_of_nonneg bot_le hp]
  refine ⟨w,hw,?_⟩
  let f : B →ₗ[A] w.valuationSubring :=
    { toFun := fun b => ⟨algebraMap B K b,HeightOneSpectrum.valuation_le_one _ b⟩
      map_add' := fun x y => Subtype.ext (map_add (algebraMap B K) x y)
      map_smul' := fun r x => by
        rw [Algebra.smul_def,Algebra.smul_def,RingHom.id_apply]
        apply Subtype.ext
        simp only [map_mul]
        rfl }
  apply Module.Finite.of_surjective f
  intro x
  obtain ⟨y,hy⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
    (A := B) (K := K) (x := (x:K)) x.property
  exact ⟨y,Subtype.ext hy⟩
end NFLift
