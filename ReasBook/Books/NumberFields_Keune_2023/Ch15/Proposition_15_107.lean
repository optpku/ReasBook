/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_110_HArtin
public import NumberFields_Keune_2023.Ch15.Proposition_15_118_HilbertClassField
public import NumberFields_Keune_2023.Ch15.Proposition_15_95_Frobenius
public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import NumberFields_Keune_2023.Ch15.Remark_15_35_SIdealClassGroup

@[expose] public section

open scoped NumberField
open IsDedekindDomain

namespace NumberField

universe u

/-- Hilbert class field reciprocity and its character dual. The two maps
are pinned by their values on prime ideals. -/
theorem exists_hilbertClassField_artin_and_dual_equiv {K L : Type u}
    [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] (hL : IsHilbertClassField K L) :
    ∃ (e : ClassGroup (𝓞 K) ≃* (L ≃ₐ[K] L))
      (d : ((L ≃ₐ[K] L) →* ℂˣ) ≃* Modulus.DirichletChar K (Modulus.one K)),
      (∀ p : HeightOneSpectrum (𝓞 K),
        Abelianization.of (e (primeClass K p)) = generalizedFrobenius K L p) ∧
      ∀ (χ : (L ≃ₐ[K] L) →* ℂˣ) (p : HeightOneSpectrum (𝓞 K))
        (hp : HeightOneSpectrum.primeIdealUnit K p ∈ (Modulus.one K).coprimeSubgroup),
        d χ (Modulus.RayClassGroup.mk (Modulus.one K)
          ⟨HeightOneSpectrum.primeIdealUnit K p, hp⟩) = χ (e (primeClass K p)) := by
  letI : IsAbelianGalois K L := hL.1
  obtain ⟨e,he⟩ := NFHilbert.equiv_artin hL
  obtain ⟨d,hd⟩ := NFHilbert.dual_one hL
  refine ⟨e,d,NFHilbert.prime_eval hL he,?_⟩
  intro χ p hp
  rw [primeClass,← ClassGroup.mk_mk0 K,he]
  exact hd χ ⟨_,hp⟩

end NumberField
