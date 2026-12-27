/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch2.Proposition_2_29_IdealLattice
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Proposition 2.14 · Keune, *Number Fields* -/

noncomputable section

public section

open scoped nonZeroDivisors

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

omit [IsDedekindDomain R] in
/-- The ambient ideal sum of two nonzero ideals is again nonzero: the carrier
`(I : Ideal R) ⊔ (J : Ideal R)` of `idealSum` lies in `nonZeroDivisors (Ideal R)`. -/
theorem idealSum_mem_nonZeroDivisors (I J : (Ideal R)⁰) :
    ((I : Ideal R) ⊔ (J : Ideal R)) ∈ nonZeroDivisors (Ideal R) :=
  by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro A hA
    apply mem_nonZeroDivisors_iff_left.mp I.2 A
    exact bot_unique ((Ideal.mul_mono_left (K := A) le_sup_left).trans (le_of_eq hA))

omit [IsDedekindDomain R] in
/-- The ambient ideal intersection of two nonzero ideals is again nonzero: the carrier
`(I : Ideal R) ⊓ (J : Ideal R)` of `idealInf` lies in `nonZeroDivisors (Ideal R)`. -/
theorem idealInf_mem_nonZeroDivisors (I J : (Ideal R)⁰) :
    ((I : Ideal R) ⊓ (J : Ideal R)) ∈ nonZeroDivisors (Ideal R) :=
  by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro A hA
    apply mem_nonZeroDivisors_iff_left.mp (I * J).2 A
    exact bot_unique ((Ideal.mul_mono_left (K := A) (le_inf Ideal.mul_le_right Ideal.mul_le_left)).trans (le_of_eq hA))

theorem idealFactorizationExponent_sup (v : HeightOneSpectrum R) (I J : (Ideal R)⁰) :
    v.idealFactorizationExponent (idealSum I J (idealSum_mem_nonZeroDivisors I J)) =
      min (v.idealFactorizationExponent I) (v.idealFactorizationExponent J) :=
  by
    let S := idealSum I J (idealSum_mem_nonZeroDivisors I J)
    have h (n : ℕ) : n ≤ v.idealFactorizationExponent S ↔ n ≤ min (v.idealFactorizationExponent I) (v.idealFactorizationExponent J) := by
      simp only [le_min_iff, ← pow_dvd_iff_le_idealFactorizationExponent, Ideal.dvd_iff_le,
        S, idealSum_coe, sup_le_iff]
    exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem idealFactorizationExponent_inf (v : HeightOneSpectrum R) (I J : (Ideal R)⁰) :
    v.idealFactorizationExponent (idealInf I J (idealInf_mem_nonZeroDivisors I J)) =
      max (v.idealFactorizationExponent I) (v.idealFactorizationExponent J) :=
  by
    let S := idealSum I J (idealSum_mem_nonZeroDivisors I J)
    let T := idealInf I J (idealInf_mem_nonZeroDivisors I J)
    have hprod : S * T = I * J := by
      apply Subtype.ext
      change (S : Ideal R) * (T : Ideal R) = (I : Ideal R) * (J : Ideal R)
      rw [show (S : Ideal R) = _ from idealSum_coe I J _, show (T : Ideal R) = _ from idealInf_coe I J _]
      exact Ideal.sup_mul_inf _ _
    have h := congrArg v.idealFactorizationExponent hprod
    rw [idealFactorizationExponent_mul, idealFactorizationExponent_mul] at h
    have hs : v.idealFactorizationExponent S = min (v.idealFactorizationExponent I) (v.idealFactorizationExponent J) :=
      idealFactorizationExponent_sup v I J
    change v.idealFactorizationExponent T = _
    omega

theorem idealSum_eq_gcd (I J : (Ideal R)⁰) :
    ((idealSum I J (idealSum_mem_nonZeroDivisors I J) : Ideal R)) =
      gcd (I : Ideal R) (J : Ideal R) :=
  by rw [idealSum_coe, Ideal.gcd_eq_sup]

theorem idealInf_eq_lcm (I J : (Ideal R)⁰) :
    ((idealInf I J (idealInf_mem_nonZeroDivisors I J) : Ideal R)) =
      lcm (I : Ideal R) (J : Ideal R) :=
  by rw [idealInf_coe, Ideal.lcm_eq_inf]

end HeightOneSpectrum

end IsDedekindDomain

namespace Ideal

variable {R : Type u}

theorem span_gcd_eq_sup [EuclideanDomain R] [GCDMonoid R] (a b : R) :
    Ideal.span {gcd a b} = Ideal.span {a} ⊔ Ideal.span {b} :=
  (_root_.span_gcd a b).trans (Ideal.span_insert a {b})

theorem span_inf_eq_lcm [EuclideanDomain R] [GCDMonoid R] (a b : R) :
    Ideal.span {a} ⊓ Ideal.span {b} = Ideal.span {lcm a b} :=
  _root_.span_singleton_inf_span_singleton a b

end Ideal

end
