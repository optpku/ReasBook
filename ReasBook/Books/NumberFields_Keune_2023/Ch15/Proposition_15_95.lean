/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_95_Frobenius
public import NumberFields_Keune_2023.Ch15.Remark_15_97_IdealGroup
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

structure GeneralizedArtinMap where

  toFun : unramifiedIdealGroup K L →* Abelianization Gal(L/K)

  map_primeIdealUnit : ∀ (𝔭 : HeightOneSpectrum (𝓞 K))
      (h𝔭 : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal),
    toFun ⟨HeightOneSpectrum.primeIdealUnit K 𝔭,
        primeIdealUnit_mem_unramifiedIdealGroup K L h𝔭⟩ = generalizedFrobenius K L 𝔭

def GeneralizedArtinMap.ofHom (toFun : unramifiedIdealGroup K L →* Abelianization Gal(L/K))
    (law : ∀ (𝔭 : HeightOneSpectrum (𝓞 K))
        (h𝔭 : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal),
      toFun ⟨HeightOneSpectrum.primeIdealUnit K 𝔭,
          primeIdealUnit_mem_unramifiedIdealGroup K L h𝔭⟩ = generalizedFrobenius K L 𝔭) :
    GeneralizedArtinMap K L :=
  ⟨toFun, law⟩

def generalizedArtinFrobeniusHom : unramifiedIdealGroup K L →* Abelianization Gal(L/K) :=
  let evaluate := Finsupp.liftAddHom fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
    zmultiplesHom (Additive (Abelianization Gal(L/K))) (Additive.ofMul (generalizedFrobenius K L 𝔭))
  evaluate.toMultiplicativeLeft.comp
    ((FractionalIdeal.countEquiv K).toMonoidHom.comp (unramifiedIdealGroup K L).subtype)

theorem generalizedArtinFrobeniusHom_apply (a : unramifiedIdealGroup K L) :
    generalizedArtinFrobeniusHom K L a =
      (FractionalIdeal.countEquiv K a.val).toAdd.prod
        (fun 𝔭 n ↦ generalizedFrobenius K L 𝔭 ^ n) := by
  rfl

theorem unramifiedIdeal_frobenius_support (a : unramifiedIdealGroup K L)
    {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : 𝔭 ∈ (FractionalIdeal.countEquiv K a.val).toAdd.support) :
    Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal := by
  by_contra hr
  exact (Finsupp.mem_support_iff.mp h𝔭)
    ((FractionalIdeal.countEquiv_apply K a.val 𝔭).trans
      (a.property 𝔭 hr))

theorem generalizedArtinFrobeniusHom_prime (𝔭 : HeightOneSpectrum (𝓞 K))
    (h𝔭 : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) :
    generalizedArtinFrobeniusHom K L ⟨HeightOneSpectrum.primeIdealUnit K 𝔭,
      primeIdealUnit_mem_unramifiedIdealGroup K L h𝔭⟩ = generalizedFrobenius K L 𝔭 := by
  classical
  have hdiv : (FractionalIdeal.countEquiv K (HeightOneSpectrum.primeIdealUnit K 𝔭)).toAdd =
      Finsupp.single 𝔭 (1 : ℤ) := by
    ext q
    rw [FractionalIdeal.countEquiv_apply]
    change FractionalIdeal.count K q (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K) = _
    rw [FractionalIdeal.count_maximal, Finsupp.single_apply]
  unfold generalizedArtinFrobeniusHom
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply,
    AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply]
  rw [hdiv, Finsupp.liftAddHom_apply_single]
  simp

def GeneralizedArtinMap.fromFrobenius : GeneralizedArtinMap K L :=
  ⟨generalizedArtinFrobeniusHom K L, generalizedArtinFrobeniusHom_prime K L⟩

theorem generalizedArtinMap_exists_unique :
    ∃! φ : unramifiedIdealGroup K L →* Abelianization Gal(L/K),
      ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal),
        φ ⟨HeightOneSpectrum.primeIdealUnit K 𝔭,
            primeIdealUnit_mem_unramifiedIdealGroup K L h𝔭⟩ = generalizedFrobenius K L 𝔭 :=
  by
    refine ⟨generalizedArtinFrobeniusHom K L, generalizedArtinFrobeniusHom_prime K L, ?_⟩
    intro φ hφ
    let S := φ.eqLocus (generalizedArtinFrobeniusHom K L)
    have hS : unramifiedIdealGroup K L ≤ S.map (unramifiedIdealGroup K L).subtype := by
      refine (unramifiedIdealGroup_closure K L).trans_le ((Subgroup.closure_le _).mpr ?_)
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨_, primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩, ?_, rfl⟩
      exact (hφ p hp).trans (generalizedArtinFrobeniusHom_prime K L p hp).symm
    apply MonoidHom.ext
    intro y
    obtain ⟨z, hz, heq⟩ := hS y.property
    have hzy : z = y := Subtype.ext heq
    exact hzy ▸ hz

end NumberField
