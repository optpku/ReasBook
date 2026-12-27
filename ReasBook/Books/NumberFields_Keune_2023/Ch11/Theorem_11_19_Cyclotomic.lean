/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Indices
public import NumberFields_Keune_2023.Ch11.Proposition_11_24
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

open scoped WithZero
open IsLocalRing IsDedekindDomain Polynomial
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace NFLift

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
lemma cyclo (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.IsTorsionFree A B] [Module.Finite A B]
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra A F] [IsFractionRing A F] [Algebra B E] [IsFractionRing B E]
    [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} F E] (hmA : IsUnit (m : A)) :
    (maximalIdeal B).ramificationIdx A = 1 ∧
      ∃ x : B, IsPrimitiveRoot x m ∧ Algebra.adjoin A {x} = ⊤ := by
  classical
  have hm := NeZero.pos m
  obtain ⟨ζ,hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {m}) F E rfl hm.ne'
  letI : IsIntegralClosure B A E := IsIntegralClosure.of_isIntegrallyClosedIn
  letI : IsGalois F E := IsCyclotomicExtension.isGalois {m} F E
  letI : Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
    let e₁ := FractionRing.algEquiv A F
    let e₂ := FractionRing.algEquiv B E
    apply (Algebra.IsSeparable.iff_of_equiv_equiv e₁.toRingEquiv e₂.toRingEquiv ?_).mpr inferInstance
    apply IsFractionRing.ringHom_ext (A := A)
    intro z
    change algebraMap F E (e₁ (algebraMap A (FractionRing A) z)) =
      e₂ (algebraMap (FractionRing A) (FractionRing B) (algebraMap A (FractionRing A) z))
    rw [e₁.commutes, ← IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing B),
      IsScalarTower.algebraMap_apply A B (FractionRing B), e₂.commutes,
      ← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A F E]

  have hi : IsIntegral A ζ :=
    ⟨X^m - C 1,monic_X_pow_sub_C _ hm.ne',by simp [hζ.pow_eq_one]⟩
  obtain ⟨x,hx⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hi
  have hprim : IsPrimitiveRoot x m :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap B E) (by rwa [hx])
      (IsFractionRing.injective B E)
  have hxp := hprim.pow_eq_one
  have hxu := hprim.isUnit hm.ne'
  have hmB : IsUnit (m : B) := by simpa using hmA.map (algebraMap A B)
  have hxgen : Algebra.adjoin F {algebraMap B E x} = ⊤ := by
    rw [hx];exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  let f : A[X] := X^m - C 1
  have hf : aeval x f = 0 := by simp [f,hxp]
  have hfu : IsUnit (aeval x f.derivative) := by
    simp only [f, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      map_mul, aeval_X, map_pow, map_natCast]
    exact hmB.mul (hxu.pow _)
  have hmu : IsUnit (aeval x (minpoly A x).derivative) := by
    obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral A E x) hf
    rw [hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hfu
    exact ((Commute.all _ _).isUnit_mul_iff.mp hfu).1
  have hcd := conductor_mul_differentIdeal A F E x hxgen
  rw [Ideal.span_singleton_eq_top.mpr hmu] at hcd
  have hc : conductor A x = ⊤ := top_unique (by rw [← hcd]; exact Ideal.mul_le_right)
  have hd : differentIdeal A B = ⊤ := top_unique (by rw [← hcd]; exact Ideal.mul_le_left)
  have hB : Algebra.adjoin A {x} = ⊤ := adjoin_eq_top_of_conductor_eq_top hc

  haveI : Algebra.IsUnramifiedAt A (maximalIdeal B) := by
    apply (not_dvd_differentIdeal_iff (A := A) (B := B)).mp
    rw [hd, Ideal.dvd_iff_le]
    exact fun h => (maximalIdeal.isMaximal B).ne_top (top_unique h)
  exact ⟨Ideal.ramificationIdx_eq_one_of_isUnramifiedAt,x,hprim,hB⟩
end NFLift
