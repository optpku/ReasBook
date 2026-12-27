/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

universe u v w x

namespace FractionalIdeal

variable (R : Type u) [CommRing R] [IsDedekindDomain R]
variable {S : Type v} [CommRing S] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
  [Module.IsTorsionFree R S]
variable {K : Type w} [Field K] [Algebra R K] [IsFractionRing R K]
variable {L : Type x} [Field L] [Algebra S L] [IsFractionRing S L]

private theorem relNorm_den_nonzero (a : S⁰) :
    (Ideal.relNorm R (Ideal.span {(a : S)}) : FractionalIdeal R⁰ K) ≠ 0 := by
  rw [coeIdeal_ne_zero, ne_eq, Ideal.relNorm_eq_bot_iff, Ideal.span_singleton_eq_bot]
  exact nonZeroDivisors.coe_ne_zero a

private theorem relNorm_div_eq {I : FractionalIdeal S⁰ L} (a : S⁰) (I₀ : Ideal S)
    (h : (Ideal.span {(a : S)} : FractionalIdeal S⁰ L) * I = I₀) :
    (Ideal.relNorm R I.num : FractionalIdeal R⁰ K) /
      (Ideal.relNorm R (Ideal.span {(I.den : S)}) : FractionalIdeal R⁰ K) =
    (Ideal.relNorm R I₀ : FractionalIdeal R⁰ K) /
      (Ideal.relNorm R (Ideal.span {(a : S)}) : FractionalIdeal R⁰ K) := by
  have hden : (Ideal.span {(I.den : S)} : FractionalIdeal S⁰ L) * I = I.num := by
    rw [coeIdeal_span_singleton]
    exact I.den_mul_self_eq_num'
  have hm : Ideal.span {(a : S)} * I.num = Ideal.span {(I.den : S)} * I₀ := by
    apply coeIdeal_injective (K := L)
    change ((Ideal.span {(a : S)} * I.num : Ideal S) : FractionalIdeal S⁰ L) =
      ((Ideal.span {(I.den : S)} * I₀ : Ideal S) : FractionalIdeal S⁰ L)
    rw [coeIdeal_mul, coeIdeal_mul, ← hden, ← h]
    ac_rfl
  have e := congrArg (Ideal.relNorm R) hm
  rw [map_mul, map_mul] at e
  apply (div_eq_div_iff (relNorm_den_nonzero R I.den) (relNorm_den_nonzero R a)).2
  have ee := congrArg (fun J : Ideal R => (J : FractionalIdeal R⁰ K)) e
  simpa only [coeIdeal_mul, mul_comm] using ee

noncomputable def relNormOfIsIntegralClosure : FractionalIdeal S⁰ L →*₀ FractionalIdeal R⁰ K where
  toFun I :=
    (Ideal.relNorm R I.num : FractionalIdeal R⁰ K) *
      ((Ideal.relNorm R (Ideal.span {(I.den : S)}) : Ideal R) : FractionalIdeal R⁰ K)⁻¹
  map_zero' := by
    simp [num_zero_eq, IsFractionRing.injective S L, Ideal.relNorm_bot]
  map_one' := by
    rw [← div_eq_mul_inv, relNorm_div_eq R 1 ⊤ (by simp)]
    simp
  map_mul' I J := by
    simp only [← div_eq_mul_inv]
    rw [relNorm_div_eq R (I.den * J.den) (I.num * J.num) (by
      rw [Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton, coeIdeal_mul,
        coeIdeal_mul]
      rw [← I.den_mul_self_eq_num', ← J.den_mul_self_eq_num', ← coeIdeal_span_singleton,
        ← coeIdeal_span_singleton]
      ac_rfl), Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton, map_mul, map_mul,
      coeIdeal_mul, coeIdeal_mul, div_mul_div_comm]

/-- Unfolding of `FractionalIdeal.relNormOfIsIntegralClosure`: the relative norm of a fractional
ideal `I` is `N (num I) * (N (den I))⁻¹`, where `num` and `den` are the numerator and denominator
of `I` and `N` is the relative ideal norm `Ideal.relNorm R`. -/
theorem relNormOfIsIntegralClosure_apply (I : FractionalIdeal S⁰ L) :
    relNormOfIsIntegralClosure R I =
      (Ideal.relNorm R I.num : FractionalIdeal R⁰ K) *
        ((Ideal.relNorm R (Ideal.span {(I.den : S)}) : Ideal R) :
          FractionalIdeal R⁰ K)⁻¹ := rfl

/-- Agreement of `FractionalIdeal.relNormOfIsIntegralClosure` with the canonical relative ideal
norm `Ideal.relNorm` on integral ideals: for an ideal `J` of `S`, viewed as a fractional ideal of
`S`, the relative norm is the integral relative norm `Ideal.relNorm R J`. -/
theorem relNormOfIsIntegralClosure_coeIdeal (J : Ideal S) :
    relNormOfIsIntegralClosure R (J : FractionalIdeal S⁰ L) =
      (Ideal.relNorm R J : FractionalIdeal R⁰ K) := by
  rw [relNormOfIsIntegralClosure_apply, ← div_eq_mul_inv,
    relNorm_div_eq R 1 J (by simp)]
  simp

end FractionalIdeal
