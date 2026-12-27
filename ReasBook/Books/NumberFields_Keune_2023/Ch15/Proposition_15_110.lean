/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_12
public import NumberFields_Keune_2023.Ch15.Proposition_15_107
public import NumberFields_Keune_2023.Ch15.Proposition_15_118_HilbertClassField
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations

/-! # Proposition 15.67 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K₀ K K₁ : Type u} [Field K₀] [NumberField K₀] [Field K] [NumberField K] [Field K₁]
  [NumberField K₁]
variable [Algebra K₀ K] [Algebra K K₁] [Algebra K₀ K₁] [IsScalarTower K₀ K K₁]
variable [FiniteDimensional K₀ K] [IsGalois K₀ K]
variable [FiniteDimensional K K₁] [IsAbelianGalois K K₁]
variable {HK HL : Type u} [Group HK] [Group HL]
variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι]

theorem isGalois_of_isHilbertClassField_tower (hK : IsGalois K₀ K)
    (h₁ : IsHilbertClassField K K₁) : IsGalois K₀ K₁ := NFHilbert.galois h₁

theorem map_conj_artinClassGroup_eq_of_isHilbertClassField (hK : IsGalois K₀ K)
    (h₁ : IsHilbertClassField K K₁) (S : ConormSystem K K₁ HK HL ι)
    (A : StarAction K₀ K K₁ HK HL ι S) (B : ConjugationAction K₀ K K₁) (𝔪 : Modulus K)
    (C : ArtinClassTwisting K₀ K K₁ HK HL ι S A 𝔪)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(K₁/K)) (hφ : 𝔪.IsArtinMapFor K₁ φ)
    (e𝔪 : 𝔪.artinClassGroup K₁ ≃* Gal(K₁/K)) (he𝔪 : 𝔪.IsArtinClassIso K₁ φ e𝔪)
    (τ : Gal(K/K₀))
    (hc : ∀ a : 𝔪.coprimeSubgroup, ∃ b : 𝔪.coprimeSubgroup,
      b.val = NFTransport.ideals τ.toRingEquiv a.val ∧
      C.star τ (Modulus.artinClassGroup.mk 𝔪 K₁ a) = Modulus.artinClassGroup.mk 𝔪 K₁ b)
    (𝔞 : 𝔪.artinClassGroup K₁) :
    B.conj τ (e𝔪 𝔞) = e𝔪 (C.star τ 𝔞) := by
  exact map_conj_artinClassGroup_eq S A B 𝔪 C φ hφ e𝔪 he𝔪
    (isGalois_of_isHilbertClassField_tower hK h₁) τ hc 𝔞

theorem isInvariant_of_isHilbertClassField (hK : IsGalois K₀ K) (h₁ : IsHilbertClassField K K₁)
    (S : ConormSystem K K₁ HK HL ι) (A : StarAction K₀ K K₁ HK HL ι S) : A.IsInvariant S.HLK := by
  exact isInvariant_of_isGalois S A (isGalois_of_isHilbertClassField_tower hK h₁)

theorem map_star_dualArtin_eq_of_isHilbertClassField (hK : IsGalois K₀ K)
    (h₁ : IsHilbertClassField K K₁) (S : ConormSystem K K₁ HK HL ι)
    (A : StarAction K₀ K K₁ HK HL ι S) (B : ConjugationAction K₀ K K₁) (𝔪 : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(K₁/K)) (hφ : 𝔪.IsArtinMapFor K₁ φ)
    (ρ : S.HLK ≃* 𝔪.artinCharacters K₁ φ) (e : (Gal(K₁/K) →* ℂˣ) ≃* S.HLK)
    (he : 𝔪.IsDualArtinIso K₁ φ S ρ e)
    (r : HK ≃* Modulus.globalRayCharacters K) (hr : NFDescent.Represents S A r)
    (hρ : ∀ y : S.HLK, (r y).val = Modulus.rayCharacterPullback 𝔪 (ρ y).val)
    (τ : Gal(K/K₀)) (ξ : Gal(K₁/K) →* ℂˣ) :
    A.star τ.symm (e ξ) = e (ξ.comp (B.conj τ).toMonoidHom) := by
  exact map_star_dualArtin_eq S A B 𝔪 φ hφ ρ e he r hr hρ
    (isGalois_of_isHilbertClassField_tower hK h₁) τ ξ

theorem exists_hilbertClassField_artin_conjugation_square (h₁ : IsHilbertClassField K K₁) :
    IsGalois K₀ K₁ ∧
    ∃ artin : ClassGroup (𝓞 K) ≃* Gal(K₁/K),
      (∀ p : HeightOneSpectrum (𝓞 K),
        Abelianization.of (artin (primeClass K p)) = generalizedFrobenius K K₁ p) ∧
      ∀ (τ : Gal(K/K₀)) (lift : Gal(K₁/K₀)),
        (∀ x : K, lift (algebraMap K K₁ x) = algebraMap K K₁ (τ x)) →
        ∀ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : K₁),
          let transport :=
            FractionalIdeal.ringEquivOfRingEquiv K K (RingOfIntegers.mapRingEquiv τ.toRingEquiv)
          artin (ClassGroup.mk K (Units.map transport.toMonoidHom I)) y =
            lift (artin (ClassGroup.mk K I) (lift.symm y)) := by
  refine ⟨isGalois_of_isHilbertClassField_tower inferInstance h₁, ?_⟩
  obtain ⟨e,he⟩ := NFHilbert.equiv_artin h₁
  refine ⟨e,NFHilbert.prime_eval h₁ he,?_⟩
  intro τ lift hσ I y
  change e (ClassGroup.mk K (NFTransport.ideals τ.toRingEquiv I)) y =
    lift (e (ClassGroup.mk K I) (lift.symm y))
  rw [he,he]
  exact congrArg (fun f : Gal(K₁/K) => f y)
    (NFTransport.artin τ.toRingEquiv lift.toRingEquiv hσ (Modulus.one K)
      (NFHilbert.hilbert_artin h₁).1.1 ⟨I,NFHilbert.cop I⟩).symm

end NumberField
