/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u v

variable {K : Type v} [Field K] [NumberField K]

namespace NumberField

namespace Modulus

structure PrimePowerCofactor (𝔫 : Modulus K) (𝔭 : HeightOneSpectrum (𝓞 K)) where

  t : ℕ

  ht : 0 < t

  ht_eq : t = 𝔫.finiteExponent 𝔭

  𝔪 : Ideal (𝓞 K)

  hm : 𝔪 ≠ ⊥

  factorization : 𝔫.finitePart = 𝔭.asIdeal ^ t * 𝔪

  not_dvd_cofactor : ¬ 𝔭.asIdeal ∣ 𝔪

theorem PrimePowerCofactor.prime_dvd {𝔫 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor 𝔫 𝔭) :
    𝔭.asIdeal ∣ 𝔫.finitePart :=
  P.factorization.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ P.ht.ne') _

theorem PrimePowerCofactor.primePower_dvd {𝔫 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor 𝔫 𝔭) :
    𝔭.asIdeal ^ P.t ∣ 𝔫.finitePart :=
  P.factorization.symm ▸ dvd_mul_right _ _

theorem PrimePowerCofactor.finitePart_eq {𝔫 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor 𝔫 𝔭) :
    𝔫.finitePart = 𝔭.asIdeal ^ P.t * P.𝔪 :=
  P.factorization

theorem PrimePowerCofactor.not_dvd {𝔫 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor 𝔫 𝔭) : ¬ 𝔭.asIdeal ∣ P.𝔪 :=
  P.not_dvd_cofactor

theorem PrimePowerCofactor.finiteExponent_eq {𝔫 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor 𝔫 𝔭) :
    𝔫.finiteExponent 𝔭 = P.t :=
  P.ht_eq.symm

def PrimePowerCofactor.cofactorModulus {𝔫 : Modulus K} {𝔭 : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor 𝔫 𝔭) : Modulus K :=
  Modulus.ofIdeal P.𝔪 P.hm

def primePowerCofactor (𝔫 : Modulus K) (𝔭 : HeightOneSpectrum (𝓞 K)) (t : ℕ) (𝔪 : Ideal (𝓞 K))
    (hm : 𝔪 ≠ ⊥) (ht : 0 < t) (ht_eq : t = 𝔫.finiteExponent 𝔭)
    (hfac : 𝔫.finitePart = 𝔭.asIdeal ^ t * 𝔪) (hcop : ¬ 𝔭.asIdeal ∣ 𝔪) :
    PrimePowerCofactor 𝔫 𝔭 where
  t := t
  ht := ht
  ht_eq := ht_eq
  𝔪 := 𝔪
  hm := hm
  factorization := hfac
  not_dvd_cofactor := hcop

theorem primePowerCofactor_t (𝔫 : Modulus K) (𝔭 : HeightOneSpectrum (𝓞 K)) (t : ℕ)
    (𝔪 : Ideal (𝓞 K)) (hm : 𝔪 ≠ ⊥) (ht : 0 < t) (ht_eq : t = 𝔫.finiteExponent 𝔭)
    (hfac : 𝔫.finitePart = 𝔭.asIdeal ^ t * 𝔪) (hcop : ¬ 𝔭.asIdeal ∣ 𝔪) :
    ((primePowerCofactor 𝔫 𝔭 t 𝔪 hm ht ht_eq hfac hcop)).t = t :=
  rfl

theorem primePowerCofactor_𝔪 (𝔫 : Modulus K) (𝔭 : HeightOneSpectrum (𝓞 K)) (t : ℕ)
    (𝔪 : Ideal (𝓞 K)) (hm : 𝔪 ≠ ⊥) (ht : 0 < t) (ht_eq : t = 𝔫.finiteExponent 𝔭)
    (hfac : 𝔫.finitePart = 𝔭.asIdeal ^ t * 𝔪) (hcop : ¬ 𝔭.asIdeal ∣ 𝔪) :
    ((primePowerCofactor 𝔫 𝔭 t 𝔪 hm ht ht_eq hfac hcop)).𝔪 = 𝔪 :=
  rfl

section Divisibility

variable {𝔭 : HeightOneSpectrum (𝓞 K)}

theorem prime_dvd_finitePart_le {𝔫 : Modulus K} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.finitePart) :
    𝔫.finitePart ≤ 𝔭.asIdeal :=
  Ideal.le_of_dvd h𝔭

end Divisibility

end Modulus

end NumberField
