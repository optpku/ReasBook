/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Indices
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public noncomputable section
open scoped WithZero
open IsLocalRing IsDedekindDomain Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false
variable {F K E : Type*} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (v : Valuation F ℤᵐ⁰) (w : Valuation K ℤᵐ⁰) (u : Valuation E ℤᵐ⁰)

set_option maxHeartbeats 1100000 in
lemma dvr [v.HasExtension w] (hv : Function.Surjective v) :
    IsDiscreteValuationRing w.valuationSubring := by
  haveI : w.IsNontrivial := by
    obtain ⟨x,hx⟩ := hv (WithZero.exp 1)
    apply Valuation.IsNontrivial_iff_exists_one_lt.mpr
    refine ⟨algebraMap F K x,?_⟩
    rw [← map_one w,← map_one (algebraMap F K), Valuation.HasExtension.val_map_lt_iff v w,
      map_one,hx,← WithZero.exp_zero,WithZero.exp_lt_exp]
    decide
  infer_instance

set_option maxHeartbeats 1100000 in
lemma finite_sub [v.HasExtension w] [w.HasExtension u] [v.HasExtension u]
    [IsDiscreteValuationRing v.valuationSubring] [Module.Finite v.valuationSubring u.valuationSubring] :
    Module.Finite v.valuationSubring w.valuationSubring ∧
    Module.Finite w.valuationSubring u.valuationSubring := by
  let A := v.valuationSubring
  let B := w.valuationSubring
  let C := u.valuationSubring
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun x => by
    apply Subtype.ext
    exact IsScalarTower.algebraMap_apply F K E (x:F)
  haveI : IsNoetherian A B := isNoetherian_of_injective
    (IsScalarTower.toAlgHom A B C).toLinearMap
    (show Function.Injective (algebraMap B C) from
      fun x y h => Subtype.ext ((algebraMap K E).injective (congrArg (fun z : C => (z:E)) h)))
  exact ⟨inferInstanceAs (Module.Finite A B),Module.Finite.of_restrictScalars_finite A B C⟩

set_option maxHeartbeats 1100000 in
lemma unram [v.HasExtension w] [IsDiscreteValuationRing v.valuationSubring]
    [IsDiscreteValuationRing w.valuationSubring] [Module.Finite v.valuationSubring w.valuationSubring]
    (hv : Function.Surjective v) (t : Valuation K ℤᵐ⁰) (ht : Function.Surjective t)
    (hx : ∀ x : F, t (algebraMap F K x) = v x) :
    (maximalIdeal w.valuationSubring).ramificationIdx v.valuationSubring = 1 := by
  let A := v.valuationSubring
  let B := w.valuationSubring
  haveI : v.HasExtension t := ⟨fun x y => by simp only [Valuation.comap_apply,hx]⟩
  haveI : Module.IsTorsionFree A B := inferInstanceAs (Module.IsTorsionFree v.integer w.integer)
  haveI : IsFractionRing A F := inferInstanceAs (IsFractionRing v.integer F)
  haveI : IsFractionRing B K := inferInstanceAs (IsFractionRing w.integer K)
  have heq : B = t.valuationSubring := by
    apply ValuationSubring.eq_of_le_of_ne_top
    · intro x h
      have hi : IsIntegral A x :=
        (Algebra.IsIntegral.isIntegral (R := A) (⟨x,h⟩ : B)).map (IsScalarTower.toAlgHom A B K)
      exact (Valuation.integer.integers t).isIntegral_iff_v_le_one.mp
        (hi.tower_top (A := t.valuationSubring))
    · obtain ⟨x,h⟩ := ht (WithZero.exp 1)
      intro htop
      have hle : t x ≤ 1 := (show x ∈ t.valuationSubring by rw [htop];exact ValuationSubring.mem_top _)
      rw [h,← WithZero.exp_zero,WithZero.exp_le_exp] at hle
      omega
  have ht' : (IsDiscreteValuationRing.maximalIdeal B).valuation K = t := by
    haveI := dvr v t hv
    have hc (C : ValuationSubring K) [IsDiscreteValuationRing C] (hC : C = t.valuationSubring) :
        (IsDiscreteValuationRing.maximalIdeal C).valuation K = t := by
      subst C
      exact canonical t ht
    exact hc B heq
  obtain ⟨z,hz⟩ := hv (WithZero.exp 1)
  have hh := power A B F K z
  rw [ht',hx,canonical v hv,hz,← WithZero.exp_nsmul,WithZero.exp_inj,
    Int.nsmul_eq_mul,mul_one] at hh
  exact_mod_cast hh.symm
end NFLift
