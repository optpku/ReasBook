/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Corollary_11_20_Ramification
public import NumberFields_Keune_2023.Ch11.Proposition_11_24
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Lemma 15.15 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero

open Polynomial IsDedekindDomain IsLocalRing
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace NumberField.LocalField

universe u v

/-- The different contains the derivative of every polynomial vanishing at an
integral primitive element. A prime not containing such a derivative is unramified. -/
private theorem unramified_at_of_primitive_derivative {A B K L : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Field K] [Field L] [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsFractionRing A K] [IsFractionRing B L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [Module.IsTorsionFree A B]
    [Module.Finite A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (x : B) (hx : Algebra.adjoin K {algebraMap B L x} = ⊤)
    (f : A[X]) (hf : aeval x f = 0) (q : Ideal B) [q.IsPrime]
    (hder : aeval x (derivative f) ∉ q) : Algebra.IsUnramifiedAt A q := by
  have h := aeval_derivative_mem_differentIdeal A K L x hx
  obtain ⟨g, rfl⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral A L x) hf
  have hm : aeval x (derivative (minpoly A x * g)) ∈ differentIdeal A B := by
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  apply (not_dvd_differentIdeal_iff (A := A) (B := B)).mp
  intro hd
  exact hder ((Ideal.dvd_iff_le.mp hd) hm)

/-- Adjoining an `n`-th root of a local unit is unramified when `n` is
a unit and the base contains a primitive `n`-th root of unity. The
multiplicative valuation value `1` represents additive valuation zero. -/
theorem isUnramifiedLocalExtension_adjoin_nthRoot_unit {F : Type u} {L : Type v}
    [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (vF : Valuation F ℤᵐ⁰) (vL : Valuation L ℤᵐ⁰)
    [vF.HasExtension vL] [vF.Compatible] [vL.Compatible]
    {n : ℕ} (hζ : (primitiveRoots n F).Nonempty) (a : Fˣ)
    (ha : vF (a : F) = 1) (hn : vF (n : F) = 1)
    (b : L) (hb : b ^ n = algebraMap F L (a : F))
    (hgen : IntermediateField.adjoin F {b} = ⊤) :
    IsUnramifiedLocalExtension vF vL := by
  classical
  have hnF : (n : F) ≠ 0 := by intro h; simp [h] at hn
  have hnz : n ≠ 0 := by intro h; subst n; simp at hn
  let A := vF.valuationSubring
  let B := vL.valuationSubring
  letI : IsDiscreteValuationRing A := by
    change IsDiscreteValuationRing vF.valuationSubring
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv vF (ValuativeRel.valuation F))]
    infer_instance
  letI : IsDiscreteValuationRing B := by
    change IsDiscreteValuationRing vL.valuationSubring
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv vL (ValuativeRel.valuation L))]
    infer_instance
  letI : Module.Finite A B := moduleFinite_valuationIntegers vF vL
  letI : Module.IsTorsionFree A B := inferInstanceAs (Module.IsTorsionFree vF.integer vL.integer)
  letI : IsFractionRing A F := inferInstanceAs (IsFractionRing vF.integer F)
  letI : IsFractionRing B L := inferInstanceAs (IsFractionRing vL.integer L)
  letI : IsIntegralClosure B A L := IsIntegralClosure.of_isIntegrallyClosedIn
  letI : Algebra.IsSeparable F L := by
    have hsep : IsSeparable F b := by
      apply Separable.of_dvd (Polynomial.separable_X_pow_sub_C (a : F) hnF a.ne_zero)
      apply minpoly.dvd F b
      simp [hb]
    apply (IntermediateField.isSeparable_top F L).mp
    rw [← hgen]
    exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F L).mpr hsep
  letI : Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
    let e₁ := FractionRing.algEquiv A F
    let e₂ := FractionRing.algEquiv B L
    apply (Algebra.IsSeparable.iff_of_equiv_equiv e₁.toRingEquiv e₂.toRingEquiv ?_).mpr inferInstance
    apply IsFractionRing.ringHom_ext (A := A)
    intro z
    change algebraMap F L (e₁ (algebraMap A (FractionRing A) z)) =
      e₂ (algebraMap (FractionRing A) (FractionRing B) (algebraMap A (FractionRing A) z))
    rw [e₁.commutes, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      IsScalarTower.algebraMap_apply A B (FractionRing B), e₂.commutes,
      ← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A F L]
  have hbval : vL b = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ vL b from bot_le) hnz).mp
    rw [← map_pow, hb, (Valuation.HasExtension.val_map_eq_one_iff vF vL _).mpr ha]
  let x : B := ⟨b,hbval.le⟩
  let c : A := ⟨(a : F),ha.le⟩
  have hpow : x ^ n = algebraMap A B c := by
    apply Subtype.ext
    exact hb
  have hgenx : Algebra.adjoin F {algebraMap B L x} = ⊤ := by
    change Algebra.adjoin F {b} = ⊤
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite F b),
      hgen,IntermediateField.top_toSubalgebra]
  intro q hq hqp
  letI : q.IsPrime := hq
  letI : q.LiesOver (maximalIdeal A) := hqp
  have hl : Algebra.IsUnramifiedAt A q := by
    refine unramified_at_of_primitive_derivative (K := F) (L := L) x hgenx (X^n-C c) ?_ q ?_
    · simp [hpow]
    · rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      simp only [map_mul, aeval_X, map_pow, map_natCast]
      intro hh
      have hu : IsUnit (n : B) := (Valuation.integer.integers vL).isUnit_iff_valuation_eq_one.mpr (by
        change vL (n : L) = 1
        rw [← map_natCast (algebraMap F L), (Valuation.HasExtension.val_map_eq_one_iff vF vL _).mpr hn])
      have hux : IsUnit x := (Valuation.integer.integers vL).isUnit_iff_valuation_eq_one.mpr hbval
      exact hq.ne_top (q.eq_top_of_isUnit_mem hh (hu.mul (hux.pow _)))
  letI : Algebra.IsUnramifiedAt A q := hl
  have heram : q.ramificationIdx A = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  refine ⟨heram,?_⟩
  have hpbot : maximalIdeal A ≠ ⊥ := by
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
    intro h
    have hmem := (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
    rw [h, Ideal.mem_bot] at hmem
    exact hπ.ne_zero hmem
  have allEq (r : (maximalIdeal A).primesOver B) : r.1 = maximalIdeal B := by
    haveI : r.1.IsPrime := r.2.1
    haveI : r.1.LiesOver (maximalIdeal A) := r.2.2
    have hrbot : r.1 ≠ ⊥ := by
      exact Ideal.ne_bot_of_mem_primesOver hpbot r.2
    exact IsLocalRing.eq_maximalIdeal (r.2.1.isMaximal hrbot)
  let r₀ : (maximalIdeal A).primesOver B := ⟨q,hq,hqp⟩
  letI : Unique ((maximalIdeal A).primesOver B) :=
    ⟨⟨r₀⟩, fun r => Subtype.ext ((allEq r).trans (allEq r₀).symm)⟩
  letI : Module.Flat A B := inferInstance
  have hh := Ideal.sum_ramification_inertia_eq_finrank (maximalIdeal A) B
  rw [Fintype.sum_unique] at hh
  have hdefault : (default : (maximalIdeal A).primesOver B) = r₀ := Subsingleton.elim _ _
  rw [hdefault] at hh
  change q.ramificationIdx A * q.inertiaDeg A = Module.finrank A B at hh
  rw [heram,one_mul] at hh
  rw [Algebra.IsAlgebraic.finrank_of_isFractionRing A F B L]
  exact hh

end NumberField.LocalField
