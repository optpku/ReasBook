/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Quotient
public import NumberFields_Keune_2023.Ch12.Corollary_12_43_Norm
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RepresentationTheory.Homological.FiniteCyclic

/-! # Corollary 12.19 · Keune, *Number Fields* -/

@[expose] public section

open scoped IsMulCommutative NumberField
open IsDedekindDomain

namespace FractionalIdeal

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic Gal(L/K)] [IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L)]

/-- The first cyclic cohomology of the fractional ideals of `L` supported on `Q` is trivial. -/
theorem idealRepSupportedAbove_h1_subsingleton (P : Set (HeightOneSpectrum (𝓞 K)))
    (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ) :
    Subsingleton (Rep.FiniteCyclicGroup.subCompNormHom (idealRepSupportedAbove L P) σ).homology :=
  NFSup.vanishing P σ hσ

/-- The zeroth cyclic cohomology at unramified primes is the quotient by the relative ideal norm. -/
theorem idealRepSupportedAbove_h0_iso_cokernel (P : Set (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ p ∈ P, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K), g ∈ Subgroup.zpowers σ) :
    Nonempty
      ((Rep.FiniteCyclicGroup.normHomCompSub (idealRepSupportedAbove L P) σ).homology ≅
        ModuleCat.of ℤ (normCokernel K L P)) :=
  NFSup.quotient P hP σ hσ

end FractionalIdeal
