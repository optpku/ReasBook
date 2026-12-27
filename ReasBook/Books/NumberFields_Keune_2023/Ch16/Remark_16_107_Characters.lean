/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch15.Proposition_15_95_Frobenius
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.FractionalIdeal.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def artinCharacters (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) : Subgroup (DirichletChar K 𝔪) where
  carrier := {χ | ∀ I : 𝔪.coprimeSubgroup, φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = 1 →
    χ (RayClassGroup.mk 𝔪 I) = 1}
  mul_mem' := by
    intro χ ψ hχ hψ I hI
    change χ (RayClassGroup.mk 𝔪 I) * ψ (RayClassGroup.mk 𝔪 I) = 1
    rw [hχ I hI, hψ I hI, mul_one]
  one_mem' := by intro I hI; rfl
  inv_mem' := by
    intro χ hχ I hI
    change (χ (RayClassGroup.mk 𝔪 I))⁻¹ = 1
    rw [hχ I hI, inv_one]

/-- Membership in `H(L : K)` at the level `𝔪`: a Dirichlet character `χ` modulo `𝔪` lies in
`𝔪.artinCharacters L φ` exactly when `χ (RayClassGroup.mk 𝔪 I) = 1` for every fractional ideal
`I ∈ I_𝔪` which is killed by the Artin map `φ`. -/
theorem mem_artinCharacters_iff (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) {χ : DirichletChar K 𝔪} :
    χ ∈ 𝔪.artinCharacters L φ ↔
      ∀ I : 𝔪.coprimeSubgroup, φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = 1 →
        χ (RayClassGroup.mk 𝔪 I) = 1 := Iff.rfl

/-- A character of `H(L : K)` vanishes on every fractional ideal `I ∈ I_𝔪` killed by the Artin
map `φ`: the elimination form of the membership criterion
`Modulus.mem_artinCharacters_iff`. -/
theorem artinCharacters_apply (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) {χ : DirichletChar K 𝔪}
    (hχ : χ ∈ 𝔪.artinCharacters L φ) {I : 𝔪.coprimeSubgroup}
    (hI : φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = 1) : χ (RayClassGroup.mk 𝔪 I) = 1 := hχ I hI

/-- The trivial character of `Cℓ_𝔪(K)` belongs to `H(L : K)`: the group of characters of
`Gal(L/K)` is nonempty, its identity being the principal character. -/
theorem one_mem_artinCharacters (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) :
    (1 : DirichletChar K 𝔪) ∈ 𝔪.artinCharacters L φ := (𝔪.artinCharacters L φ).one_mem

def IsArtinMapFor (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) : Prop :=
  𝔪.IsFor L φ ∧ Function.Surjective φ ∧
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
      Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
        generalizedFrobenius K L 𝔭

theorem isArtinMapFor_iff (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) :
    𝔪.IsArtinMapFor L φ ↔ 𝔪.IsFor L φ ∧ Function.Surjective φ ∧
      ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
        Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
          generalizedFrobenius K L 𝔭 := Iff.rfl

theorem IsArtinMapFor.ofData (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hIsFor : 𝔪.IsFor L φ)
    (hsurj : Function.Surjective φ)
    (hfrob : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
      Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
        generalizedFrobenius K L 𝔭) :
    𝔪.IsArtinMapFor L φ := ⟨hIsFor, hsurj, hfrob⟩

theorem IsArtinMapFor.isFor (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (hφ : 𝔪.IsArtinMapFor L φ) :
    𝔪.IsFor L φ := hφ.1

/-- The Artin map `φ` of `L : K` at the level `𝔪` is surjective. -/
theorem IsArtinMapFor.surjective (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (hφ : 𝔪.IsArtinMapFor L φ) :
    Function.Surjective φ := hφ.2.1

/-- The Frobenius condition of the Artin-map interface in elimination form: at a finite prime `𝔭`
of `K` unramified in `L`, the Artin map `φ` agrees with the generalized Frobenius `φ_𝔭^(L)`. -/
theorem IsArtinMapFor.apply_primeIdealUnit (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (hφ : 𝔪.IsArtinMapFor L φ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) :
    Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
      generalizedFrobenius K L 𝔭 := hφ.2.2 𝔭 h𝔭

end Modulus

end NumberField
