/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Units.Hom

@[expose] public section

noncomputable section

open scoped nonZeroDivisors
open IsDedekindDomain

universe u v

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type v} [Field K] [Algebra R K]
  [IsFractionRing R K]

noncomputable def fractionalIdealCounts (I : (FractionalIdeal R⁰ K)ˣ) :
    HeightOneSpectrum R →₀ ℤ :=
  Finsupp.mk (FractionalIdeal.finite_factors (I : FractionalIdeal R⁰ K)).toFinset
    (fun v ↦ FractionalIdeal.count K v (I : FractionalIdeal R⁰ K))
    (fun v ↦ by rw [Set.Finite.mem_toFinset, Set.mem_compl_iff, Set.mem_setOf_eq])

/-- The `_apply` companion of `fractionalIdealCounts`: the `𝔭`-th coordinate is the `𝔭`-adic
valuation `v_𝔭(𝔞)`. -/
theorem fractionalIdealCounts_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    fractionalIdealCounts I v = FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) :=
  rfl

noncomputable def fractionalIdealOfCounts (exps : HeightOneSpectrum R →₀ ℤ) :
    (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (exps.prod (fun v n ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ n))
    (Finsupp.prod_ne_zero_iff.mpr (fun v _ ↦ zpow_ne_zero _ (by
      rw [FractionalIdeal.coeIdeal_ne_zero]; exact v.ne_bot)))

/-- The `_apply` companion of `fractionalIdealOfCounts`: the underlying fractional ideal of the
unit attached to `(n_𝔭)_𝔭` is the finite product `∏_𝔭 𝔭 ^ n_𝔭`. -/
theorem fractionalIdealOfCounts_apply (exps : HeightOneSpectrum R →₀ ℤ) :
    ((fractionalIdealOfCounts exps : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      exps.prod (fun v n ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ n) :=
  rfl

noncomputable def fractionalIdealEquivFinsupp :
    (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Multiplicative.ofAdd (fractionalIdealCounts I)
  invFun exps := fractionalIdealOfCounts exps.toAdd
  map_mul' I J := by
    change fractionalIdealCounts (I * J) = fractionalIdealCounts I + fractionalIdealCounts J
    ext v
    exact FractionalIdeal.count_mul K v I.ne_zero J.ne_zero
  left_inv I := by
    apply Units.ext
    rw [fractionalIdealOfCounts_apply, Finsupp.prod]
    have h := FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.ne_zero
    rw [finprod_eq_finsetProd_of_mulSupport_subset (s := (fractionalIdealCounts I).support)] at h
    · exact h
    · intro v hv
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, fractionalIdealCounts_apply]
      intro hz
      apply hv
      change (v.asIdeal : FractionalIdeal R⁰ K) ^ FractionalIdeal.count K v I = 1
      rw [hz, zpow_zero]
  right_inv e := by
    change fractionalIdealCounts (fractionalIdealOfCounts e.toAdd : (FractionalIdeal R⁰ K)ˣ) = e.toAdd
    ext v
    exact FractionalIdeal.count_finsuppProd K v e.toAdd

theorem fractionalIdealEquivFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    (fractionalIdealEquivFinsupp I).toAdd v =
      FractionalIdeal.count K v (I : FractionalIdeal R⁰ K) :=
  rfl

theorem fractionalIdealEquivFinsupp_symm_apply (exps : HeightOneSpectrum R →₀ ℤ) :
    ((fractionalIdealEquivFinsupp : (FractionalIdeal R⁰ K)ˣ ≃*
        Multiplicative (HeightOneSpectrum R →₀ ℤ)).symm (Multiplicative.ofAdd exps)) =
      fractionalIdealOfCounts exps :=
  rfl

theorem fractionalIdealEquivFinsupp_single (v : HeightOneSpectrum R) :
    ((fractionalIdealEquivFinsupp : (FractionalIdeal R⁰ K)ˣ ≃*
        Multiplicative (HeightOneSpectrum R →₀ ℤ))
        (fractionalIdealOfCounts (Finsupp.single v 1))).toAdd =
      Finsupp.single v 1 :=
  by
    exact congrArg Multiplicative.toAdd
      ((@fractionalIdealEquivFinsupp R _ _ K _ _ _).apply_symm_apply
        (Multiplicative.ofAdd (Finsupp.single v 1)))

end IsDedekindDomain.HeightOneSpectrum

end

end
