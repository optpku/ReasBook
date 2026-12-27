/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

@[expose] public section

noncomputable section

open scoped nonZeroDivisors
open IsDedekindDomain

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

noncomputable def idealFactorizationExponent (v : HeightOneSpectrum R) (I : (Ideal R)⁰) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (I : Ideal R)).factors

theorem idealFactorizationExponent_apply (v : HeightOneSpectrum R) (I : (Ideal R)⁰) :
    v.idealFactorizationExponent I = (Associates.mk v.asIdeal).count (Associates.mk (I : Ideal R)).factors :=
  rfl

theorem idealFactorizationExponent_mul (v : HeightOneSpectrum R) (I J : (Ideal R)⁰) :
    v.idealFactorizationExponent (I * J) = v.idealFactorizationExponent I + v.idealFactorizationExponent J :=
  by
    change (Associates.mk v.asIdeal).count (Associates.mk ((I : Ideal R) * (J : Ideal R))).factors = _
    rw [← Associates.mk_mul_mk]
    exact Associates.count_mul (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero I.2))
      (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero J.2)) v.associates_irreducible

theorem idealFactorizationExponent_one (v : HeightOneSpectrum R) : v.idealFactorizationExponent 1 = 0 :=
  by
    change (Associates.mk v.asIdeal).count (Associates.mk (1 : Ideal R)).factors = 0
    rw [Associates.mk_one, Associates.factors_one, Associates.count_zero v.associates_irreducible]

theorem idealFactorizationExponent_self (v : HeightOneSpectrum R) :
    v.idealFactorizationExponent ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩ = 1 :=
  Associates.count_self v.associates_irreducible

theorem pow_dvd_iff_le_idealFactorizationExponent (v : HeightOneSpectrum R) (I : (Ideal R)⁰) (n : ℕ) :
    v.asIdeal ^ n ∣ (I : Ideal R) ↔ n ≤ v.idealFactorizationExponent I :=
  by
    rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
    exact Associates.prime_pow_dvd_iff_le
      (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero I.2)) v.associates_irreducible

theorem idealFactorizationExponent_maxPowDividing (v : HeightOneSpectrum R) (I : (Ideal R)⁰) :
    v.maxPowDividing (I : Ideal R) = v.asIdeal ^ v.idealFactorizationExponent I :=
  rfl

theorem idealFactorizationExponent_eq_zero_iff (v : HeightOneSpectrum R) (I : (Ideal R)⁰) :
    v.idealFactorizationExponent I = 0 ↔ ¬ v.asIdeal ∣ (I : Ideal R) :=
  by
    have hn := v.pow_dvd_iff_le_idealFactorizationExponent I 1
    rw [pow_one] at hn
    rw [hn]
    omega

theorem idealFactorizationExponent_eq_fractionalIdeal_count {K : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (I : (Ideal R)⁰) :
    v.idealFactorizationExponent I = (FractionalIdeal.count K v (I : FractionalIdeal R⁰ K)).toNat :=
  by
    rw [FractionalIdeal.count_coe K v (nonZeroDivisors.ne_zero I.2)]
    rfl

end HeightOneSpectrum

end IsDedekindDomain
