/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_DualTransport
public import NumberFields_Keune_2023.Ch15.Remark_15_9_CharacterTransport
public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch13.Definition_13_54
public import NumberFields_Keune_2023.Ch13.Definition_13_67
public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import NumberFields_Keune_2023.Ch15.Proposition_15_12_GaloisAction
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import NumberFields_Keune_2023.Ch19.Example_19_69_Conorm
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.RingTheory.FractionalIdeal.Basic

/-! # Lemma 15.5 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K L K' L' : Type u} [Field K] [Field L] [Field K'] [Field L']
variable [NumberField K] [NumberField L] [NumberField K'] [NumberField L']
variable [Algebra K L] [Algebra K' L']
variable [FiniteDimensional K L] [IsAbelianGalois K L]
variable [FiniteDimensional K' L'] [IsAbelianGalois K' L']
variable {HK HL HK' HL' : Type u} [Group HK] [Group HL] [Group HK'] [Group HL']
variable {ι ι' : Type u} [Preorder ι] [IsDirectedOrder ι] [Preorder ι'] [IsDirectedOrder ι']

structure SigmaTransport (σ : L ≃+* L') (σK : K ≃+* K')
    (hσ : ∀ x : K, σ (algebraMap K L x) = algebraMap K' L' (σK x))
    (𝔪 : Modulus K) (𝔪' : Modulus K') (S : ConormSystem K L HK HL ι)
    (S' : ConormSystem K' L' HK' HL' ι') where

  fSigma : Gal(L/K) ≃* Gal(L'/K')
  /-- The defining law of `f_σ`: as a function on `L'` it is conjugation by `σ`,
  `f_σ(τ)(y) = σ (τ (σ⁻¹ y))`. -/
  fSigma_spec : ∀ (τ : Gal(L/K)) (y : L'), fSigma τ y = σ (τ (σ.symm y))
  /-- The transport `σ* : Cℓ_𝔪(L : K) ≃* Cℓ_{σ𝔪}(σL : σK)` of the Artin class group. -/
  sigmaCl : 𝔪.artinClassGroup L ≃* 𝔪'.artinClassGroup L'

  sigmaH : S'.HLK ≃* S.HLK

def SigmaTransport.ofConjugation (σ : L ≃+* L') (σK : K ≃+* K')
    (hσ : ∀ x : K, σ (algebraMap K L x) = algebraMap K' L' (σK x))
    (𝔪 : Modulus K) (𝔪' : Modulus K') (S : ConormSystem K L HK HL ι)
    (S' : ConormSystem K' L' HK' HL' ι')
    (fSigma : Gal(L/K) ≃* Gal(L'/K'))
    (fSigma_spec : ∀ (τ : Gal(L/K)) (y : L'), fSigma τ y = σ (τ (σ.symm y)))
    (sigmaCl : 𝔪.artinClassGroup L ≃* 𝔪'.artinClassGroup L')
    (sigmaH : S'.HLK ≃* S.HLK) : SigmaTransport σ σK hσ 𝔪 𝔪' S S' :=
  ⟨fSigma, fSigma_spec, sigmaCl, sigmaH⟩

variable {σ : L ≃+* L'} {σK : K ≃+* K'}
variable {hσ : ∀ x : K, σ (algebraMap K L x) = algebraMap K' L' (σK x)}
variable {𝔪 : Modulus K} {𝔪' : Modulus K'} {S : ConormSystem K L HK HL ι}
variable {S' : ConormSystem K' L' HK' HL' ι'}

namespace SigmaTransport

theorem fSigma_apply (E : SigmaTransport σ σK hσ 𝔪 𝔪' S S') (τ : Gal(L/K)) (y : L') :
    E.fSigma τ y = σ (τ (σ.symm y)) := E.fSigma_spec τ y

def fSigmaDual (E : SigmaTransport σ σK hσ 𝔪 𝔪' S S') :
    (Gal(L'/K') →* ℂˣ) →* (Gal(L/K) →* ℂˣ) :=
  MonoidHom.compHom' E.fSigma.toMonoidHom

/-- The value of the transpose `f_σ^∨` at a character `η` of `Gal(σ(L) : σ(K))`:
`f_σ^∨(η) = η ∘ f_σ`. -/
theorem fSigmaDual_apply (E : SigmaTransport σ σK hσ 𝔪 𝔪' S S')
    (η : Gal(L'/K') →* ℂˣ) :
    E.fSigmaDual η = η.comp E.fSigma.toMonoidHom := rfl

open Modulus
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
/-- Naturality on a pair of ideal representatives related by the base field isomorphism. -/
theorem map_representative (E : SigmaTransport σ σK hσ 𝔪 𝔪' S S')
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ)
    (φ' : (FractionalIdeal (𝓞 K')⁰ K')ˣ →* Gal(L'/K')) (hφ' : 𝔪'.IsArtinMapFor L' φ')
    (a : 𝔪.coprimeSubgroup) (b : 𝔪'.coprimeSubgroup)
    (hb : b.val = NFTransport.ideals σK a.val) :
    E.fSigma (φ a.val) = φ' b.val := by
  have hc : E.fSigma = NFTransport.conjugate σK σ hσ := by
    apply MulEquiv.ext
    intro τ
    exact AlgEquiv.ext (E.fSigma_spec τ)
  rw [hc,← NFChange.agree 𝔪 φ hφ a,← NFChange.agree 𝔪' φ' hφ' b,hb]
  exact NFTransport.artin σK σ hσ 𝔪 hφ.1.1 a

set_option maxHeartbeats 2000000 in
theorem map_artinClassGroup (E : SigmaTransport σ σK hσ 𝔪 𝔪' S S')
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ)
    (e𝔪 : 𝔪.artinClassGroup L ≃* Gal(L/K)) (he𝔪 : 𝔪.IsArtinClassIso L φ e𝔪)
    (φ' : (FractionalIdeal (𝓞 K')⁰ K')ˣ →* Gal(L'/K')) (hφ' : 𝔪'.IsArtinMapFor L' φ')
    (e𝔪' : 𝔪'.artinClassGroup L' ≃* Gal(L'/K')) (he𝔪' : 𝔪'.IsArtinClassIso L' φ' e𝔪')
    (hCl : ∀ a : 𝔪.coprimeSubgroup, ∃ b : 𝔪'.coprimeSubgroup,
      b.val = NFTransport.ideals σK a.val ∧
      E.sigmaCl (artinClassGroup.mk 𝔪 L a) = artinClassGroup.mk 𝔪' L' b)
    (𝔞 : 𝔪.artinClassGroup L) :
    E.fSigma (e𝔪 𝔞) = e𝔪' (E.sigmaCl 𝔞) := by
  obtain ⟨a,rfl⟩ := artinClassGroup.mk_surjective 𝔪 L 𝔞
  obtain ⟨b,hb,he⟩ := hCl a
  rw [he,he𝔪 a,he𝔪' b]
  exact map_representative E φ hφ φ' hφ' a b hb

set_option maxHeartbeats 2000000 in
theorem map_dualArtin (E : SigmaTransport σ σK hσ 𝔪 𝔪' S S')
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ)
    (ρ : S.HLK ≃* 𝔪.artinCharacters L φ) (e : (Gal(L/K) →* ℂˣ) ≃* S.HLK)
    (he : 𝔪.IsDualArtinIso L φ S ρ e)
    (φ' : (FractionalIdeal (𝓞 K')⁰ K')ˣ →* Gal(L'/K')) (hφ' : 𝔪'.IsArtinMapFor L' φ')
    (ρ' : S'.HLK ≃* 𝔪'.artinCharacters L' φ') (e' : (Gal(L'/K') →* ℂˣ) ≃* S'.HLK)
    (he' : 𝔪'.IsDualArtinIso L' φ' S' ρ' e')
    (hH : ∀ a : 𝔪.coprimeSubgroup, ∃ b : 𝔪'.coprimeSubgroup,
      b.val = NFTransport.ideals σK a.val ∧ ∀ ξ : S'.HLK,
      (ρ (E.sigmaH ξ)).val (RayClassGroup.mk 𝔪 a) = (ρ' ξ).val (RayClassGroup.mk 𝔪' b))
    (η : Gal(L'/K') →* ℂˣ) :
    E.sigmaH (e' η) = e (E.fSigmaDual η) := by
  apply ρ.injective
  apply Subtype.ext
  apply MonoidHom.ext
  intro z
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨b,hb,hξ⟩ := hH a
  exact (hξ (e' η)).trans ((he' η b).trans
    ((congrArg η (map_representative E φ hφ φ' hφ' a b hb)).symm.trans
      (he (E.fSigmaDual η) a).symm))

end SigmaTransport

end NumberField

namespace NumberField

set_option maxHeartbeats 2000000 in
/-- Character transport is fixed by transport on each actual ray level. -/
def IsGlobalRayTransport {F F' : Type u} [Field F] [Field F'] [NumberField F] [NumberField F']
    (e : F ≃+* F') (t : Modulus.globalRayCharacters F ≃* Modulus.globalRayCharacters F') : Prop :=
  ∀ (m : Modulus F) (ψ : Modulus.DirichletChar F m) (χ : Modulus.globalRayCharacters F),
    χ.val = Modulus.rayCharacterPullback m ψ →
      (t χ).val = Modulus.rayCharacterPullback (m.mapEquiv e) (ψ.mapEquiv e)

open NFTransport NFChange Modulus
set_option backward.isDefEq.respectTransparency false

lemma global_transport_spec {F F' : Type u} [Field F] [Field F']
    [NumberField F] [NumberField F'] (e : F ≃+* F') :
    IsGlobalRayTransport e (globalEquiv e) := by
  intro m ψ χ h
  change χ.val.comp (limit e) = _
  rw [h,level_apply]

/-- Transport by a number-field isomorphism is defined on all global ray characters. -/
theorem exists_globalRayTransport {F F' : Type u} [Field F] [Field F']
    [NumberField F] [NumberField F'] (e : F ≃+* F') :
    ∃ t : Modulus.globalRayCharacters F ≃* Modulus.globalRayCharacters F',
      IsGlobalRayTransport e t := by
  exact ⟨globalEquiv e,global_transport_spec e⟩

-- The simultaneous existence statement checks all seven transport maps together.
set_option maxHeartbeats 12000000 in

theorem exists_canonicalArtinTransport
    {K K' L L' : Type u} [Field K] [Field K'] [Field L] [Field L']
    [NumberField K] [NumberField K'] [NumberField L] [NumberField L']
    [Algebra K L] [Algebra K' L'] [FiniteDimensional K L] [FiniteDimensional K' L']
    [IsAbelianGalois K L] [IsAbelianGalois K' L']
    (e : K ≃+* K') (σ : L ≃+* L')
    (hs : ∀ x : K, σ (algebraMap K L x) = algebraMap K' L' (e x))
    (m : Modulus K) (hm : ArtinAtModulus.IsModulusForExtension m L) :
    let m' := m.mapEquiv e
    ∃ h₁ : ArtinAtModulus.ContainsRamifiedPrimes m L,
    ∃ h₂ : ArtinAtModulus.ContainsRamifiedPrimes m' L',
    ∃ (a₁ : m.artinClassGroup L ≃* Gal(L/K)) (a₂ : m'.artinClassGroup L' ≃* Gal(L'/K')),
    ∃ (c : Gal(L/K) ≃* Gal(L'/K')) (s : m.artinClassGroup L ≃* m'.artinClassGroup L'),
    ∃ (d₁ : (Gal(L/K) →* ℂˣ) ≃* DirichletCharKernel K L)
      (d₂ : (Gal(L'/K') →* ℂˣ) ≃* DirichletCharKernel K' L')
      (t : Modulus.globalRayCharacters K' ≃* Modulus.globalRayCharacters K),
      (∀ b : m.coprimeSubgroup,
        a₁ (Modulus.artinClassGroup.mk m L b) =
          ArtinAtModulus.restrictedArtinMap
            (ArtinAtModulus.canonicalGeneralizedArtinMap (K := K) (L := L)) m h₁ b ∧
        s (Modulus.artinClassGroup.mk m L b) = Modulus.artinClassGroup.mk m' L'
          (Modulus.DirichletChar.idealMapEquiv e m b)) ∧
      (∀ b : m'.coprimeSubgroup,
        a₂ (Modulus.artinClassGroup.mk m' L' b) =
          ArtinAtModulus.restrictedArtinMap
            (ArtinAtModulus.canonicalGeneralizedArtinMap (K := K') (L := L')) m' h₂ b) ∧
      (∀ g x, c g (σ x) = σ (g x)) ∧
      (∀ z, c (a₁ z) = a₂ (s z)) ∧
      (∀ χ : Gal(L/K) →* ℂˣ, ∃ ψ : Modulus.DirichletChar K m,
        Modulus.rayCharacterPullback m ψ = (d₁ χ).val.val ∧
        ∀ b : m.coprimeSubgroup,
          ψ (Modulus.RayClassGroup.mk m b) = χ (a₁ (Modulus.artinClassGroup.mk m L b))) ∧
      (∀ χ : Gal(L'/K') →* ℂˣ, ∃ ψ : Modulus.DirichletChar K' m',
        Modulus.rayCharacterPullback m' ψ = (d₂ χ).val.val ∧
        ∀ b : m'.coprimeSubgroup,
          ψ (Modulus.RayClassGroup.mk m' b) = χ (a₂ (Modulus.artinClassGroup.mk m' L' b))) ∧
      IsGlobalRayTransport e.symm t ∧
      ∀ χ : Gal(L'/K') →* ℂˣ, t (d₂ χ).val = (d₁ (χ.comp c.toMonoidHom)).val := by
  intro m'
  have h := of_level m hm
  have h' := to_level e σ hs m h
  obtain ⟨a,ha⟩ := NFReciprocity.iso m _ h
  obtain ⟨b,hb⟩ := NFReciprocity.iso m' _ h'
  let c := conjugate e σ hs
  let s := (a.trans c).trans b.symm
  refine ⟨h.1.1,h'.1.1,a,b,c,s,dual m h,dual m' h',globalEquiv e.symm,?_,?_,?_,?_,
    dual_spec m h a ha,dual_spec m' h' b hb,global_transport_spec e.symm,dual_commute e σ hs m h⟩
  · intro I
    refine ⟨(ha I).trans (canonical m h.1.1 I),?_⟩
    apply b.injective
    change b (b.symm (c (a (artinClassGroup.mk m L I)))) = _
    rw [b.apply_symm_apply,ha I,hb]
    exact artin e σ hs m h.1.1 I
  · intro I
    exact (hb I).trans (canonical m' h'.1.1 I)
  · intro g x
    change σ (g (σ.symm (σ x))) = _
    rw [σ.symm_apply_apply]
  · intro z
    exact (b.apply_symm_apply (c (a z))).symm

end NumberField
