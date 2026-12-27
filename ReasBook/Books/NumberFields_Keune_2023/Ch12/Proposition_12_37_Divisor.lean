/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

noncomputable section

open scoped nonZeroDivisors
open IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

noncomputable def primeIdealUnit (K : Type u) [Field K] {R : Type u} [CommRing R]
    [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (𝔮 : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  FractionalIdeal.mk0 K
    ⟨𝔮.asIdeal,
      mem_nonZeroDivisors_iff_ne_zero.mpr
        (fun h => 𝔮.ne_bot (h.trans Ideal.zero_eq_bot))⟩

@[simp] theorem coe_primeIdealUnit_count (K : Type u) [Field K] {R : Type u} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] (q : HeightOneSpectrum R) :
    (primeIdealUnit K q : FractionalIdeal R⁰ K) = q.asIdeal := rfl

end HeightOneSpectrum

end IsDedekindDomain

namespace FractionalIdeal

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

noncomputable def countEquiv :
    (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Multiplicative.ofAdd <|
    Finsupp.ofSupportFinite
      (fun 𝔮 : IsDedekindDomain.HeightOneSpectrum R =>
        FractionalIdeal.count K 𝔮 (I : FractionalIdeal R⁰ K))
      (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I : FractionalIdeal R⁰ K)))
  invFun exps := ∏ᶠ 𝔮 : HeightOneSpectrum R,
    HeightOneSpectrum.primeIdealUnit K (R := R) 𝔮 ^ exps.toAdd 𝔮
  left_inv := by
    intro I
    apply Units.ext
    change (Units.coeHom _) (∏ᶠ q : HeightOneSpectrum R, primeIdealUnit K q ^ count K q (I : FractionalIdeal R⁰ K)) = ↑I
    have hf : Function.HasFiniteMulSupport (fun q : HeightOneSpectrum R => primeIdealUnit K q ^ count K q (I : FractionalIdeal R⁰ K)) := by
      apply (Filter.eventually_cofinite.mp (finite_factors (I : FractionalIdeal R⁰ K))).subset
      intro q hq hzero
      exact hq (by simp [hzero])
    rw [map_finprod (Units.coeHom _) hf]
    simpa only [map_zpow, Units.coeHom_apply, coe_primeIdealUnit_count] using FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero I)
  right_inv := by
    intro exps
    apply Multiplicative.toAdd.injective
    ext v
    change count K v (↑(∏ᶠ q : HeightOneSpectrum R, primeIdealUnit K q ^ exps.toAdd q)) = exps.toAdd v
    have hf : Function.HasFiniteMulSupport (fun q : HeightOneSpectrum R => primeIdealUnit K q ^ exps.toAdd q) := by
      apply exps.toAdd.hasFiniteSupport.subset
      intro q hq hzero
      exact hq (by simp [hzero])
    change count K v ((Units.coeHom _) (∏ᶠ q : HeightOneSpectrum R, primeIdealUnit K q ^ exps.toAdd q)) = exps.toAdd v
    rw [map_finprod (Units.coeHom _) hf]
    simpa only [map_zpow, Units.coeHom_apply, coe_primeIdealUnit_count] using count_finprod K v exps.toAdd (Filter.eventually_cofinite.mpr exps.toAdd.hasFiniteSupport)
  map_mul' := by
    intro I J
    apply Multiplicative.toAdd.injective
    ext v
    exact count_mul K v (Units.ne_zero I) (Units.ne_zero J)

theorem countEquiv_apply (I : (FractionalIdeal R⁰ K)ˣ) (𝔮 : HeightOneSpectrum R) :
    (countEquiv K I).toAdd 𝔮 = count K 𝔮 (I : FractionalIdeal R⁰ K) :=
  rfl

end FractionalIdeal

namespace IsDedekindDomain

namespace HeightOneSpectrum

noncomputable def doubleSumEquiv (R : Type u) (S : Type u) [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S] :
    (HeightOneSpectrum S →₀ ℤ) ≃+
      Π₀ 𝔭 : HeightOneSpectrum R, {𝔮 : HeightOneSpectrum S // under R 𝔮 = 𝔭} →₀ ℤ :=
  (Finsupp.domCongr (Equiv.sigmaFiberEquiv (fun 𝔮 : HeightOneSpectrum S ↦ under R 𝔮)).symm).trans
    sigmaFinsuppAddEquivDFinsupp

end HeightOneSpectrum

end IsDedekindDomain
