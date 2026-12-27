/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch2.Corollary_2_60
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Theorem 2.36 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors
open IsDedekindDomain

universe u v

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type v} [Field K] [Algebra R K]
  [IsFractionRing R K]

noncomputable def fractionalIdealBasisAddEquiv (hR : ¬IsField R) :
    (MaximalSpectrum R →₀ ℤ) ≃+ Additive (FractionalIdeal R⁰ K)ˣ :=
  (Finsupp.domCongr (equivMaximalSpectrum hR).symm).trans
    (MulEquiv.toAdditiveLeft (@fractionalIdealEquivFinsupp R _ _ K _ _ _)).symm

noncomputable def fractionalIdealBasisEquiv (hR : ¬IsField R) :
    (MaximalSpectrum R →₀ ℤ) ≃ Additive (FractionalIdeal R⁰ K)ˣ :=
  (fractionalIdealBasisAddEquiv hR).toEquiv

noncomputable def fractionalIdealBasisLinearEquiv (hR : ¬IsField R) :
    (MaximalSpectrum R →₀ ℤ) ≃ₗ[ℤ] Additive (FractionalIdeal R⁰ K)ˣ :=
  (fractionalIdealBasisAddEquiv hR).toIntLinearEquiv

noncomputable def fractionalIdealBasis (hR : ¬IsField R) :
    Module.Basis (MaximalSpectrum R) ℤ (Additive (FractionalIdeal R⁰ K)ˣ) :=
  Finsupp.basisSingleOne.map (fractionalIdealBasisLinearEquiv hR)

theorem fractionalIdealBasis_apply (hR : ¬IsField R) (𝔭 : MaximalSpectrum R) :
    @fractionalIdealBasis R _ _ K _ _ _ hR 𝔭 =
      Additive.ofMul (fractionalIdealOfCounts
        (Finsupp.single ((equivMaximalSpectrum hR).symm 𝔭) 1)) :=
  by
    simp only [fractionalIdealBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne,
      fractionalIdealBasisLinearEquiv, AddEquiv.coe_toIntLinearEquiv, fractionalIdealBasisAddEquiv,
      AddEquiv.trans_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    change Additive.ofMul ((@fractionalIdealEquivFinsupp R _ _ K _ _ _).symm
      (Multiplicative.ofAdd (Finsupp.single ((equivMaximalSpectrum hR).symm 𝔭) 1))) = _
    rw [fractionalIdealEquivFinsupp_symm_apply]

theorem fractionalIdealBasis_repr_apply (hR : ¬IsField R)
    (𝔞 : Additive (FractionalIdeal R⁰ K)ˣ) (𝔭 : MaximalSpectrum R) :
    (@fractionalIdealBasis R _ _ K _ _ _ hR).repr 𝔞 𝔭 =
      FractionalIdeal.count K ((equivMaximalSpectrum hR).symm 𝔭) 𝔞.toMul :=
  by
    simp only [fractionalIdealBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
      Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, fractionalIdealBasisLinearEquiv,
      AddEquiv.coe_symm_toIntLinearEquiv, fractionalIdealBasisAddEquiv, AddEquiv.symm_trans_apply,
      AddEquiv.symm_symm, Finsupp.domCongr_symm, Equiv.symm_symm, Finsupp.domCongr_apply]
    change (Finsupp.equivMapDomain (equivMaximalSpectrum hR)
      (fractionalIdealEquivFinsupp 𝔞.toMul).toAdd) 𝔭 = _
    rw [Finsupp.equivMapDomain_apply, fractionalIdealEquivFinsupp_apply]

end IsDedekindDomain.HeightOneSpectrum

end

end
