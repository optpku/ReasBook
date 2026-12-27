/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import NumberFields_Keune_2023.Ch15.Proposition_15_74_LocalArtinMap
public import NumberFields_Keune_2023.Ch15.Proposition_15_12_GaloisAction
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import NumberFields_Keune_2023.Ch19.Example_19_69_Conorm
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.FieldTheory.Galois.Notation

@[expose] public section

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def dualArtin (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ) :
    (Gal(L/K) →* ℂˣ) →* 𝔪.artinCharacters L φ where
  toFun ξ :=
    ⟨QuotientGroup.lift (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)
        (ξ.comp (φ.comp (𝔪.coprimeSubgroup).subtype)) (by
          intro I hI
          change ξ (φ I.val) = 1
          rw [show φ I.val = 1 from hφ.2 hI, map_one]), by
        intro I hI
        change ξ (φ I.val) = 1
        rw [hI, map_one]⟩
  map_one' := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' ξ ψ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem dualArtin_apply (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ)
    (ξ : Gal(L/K) →* ℂˣ) (I : 𝔪.coprimeSubgroup) :
    (dualArtin 𝔪 L φ hφ ξ : DirichletChar K 𝔪) (RayClassGroup.mk 𝔪 I) =
      ξ (φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) := rfl

theorem dualArtin_bijective (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ)
    (hsurj : Function.Surjective (φ.comp (𝔪.coprimeSubgroup).subtype)) :
    Function.Bijective (dualArtin 𝔪 L φ hφ) := by
  constructor
  · intro ξ ψ h
    apply MonoidHom.ext
    intro g
    obtain ⟨I,rfl⟩ := hsurj g
    exact congrArg (fun c : 𝔪.artinCharacters L φ => c.val (RayClassGroup.mk 𝔪 I)) h
  · intro χ
    let f := φ.comp 𝔪.coprimeSubgroup.subtype
    let g := χ.val.comp (RayClassGroup.mk 𝔪)
    have hker : f.ker ≤ g.ker := by
      intro I hI
      exact χ.property I hI
    let e := QuotientGroup.quotientKerEquivOfSurjective f hsurj
    let ξ := (QuotientGroup.lift f.ker g hker).comp e.symm.toMonoidHom
    refine ⟨ξ, ?_⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective x
    change (dualArtin 𝔪 L φ hφ ξ).val (RayClassGroup.mk 𝔪 I) = χ.val (RayClassGroup.mk 𝔪 I)
    rw [dualArtin_apply]
    have he : e.symm (f I) = QuotientGroup.mk I := by
      apply e.injective
      rw [MulEquiv.apply_symm_apply]
      rfl
    change QuotientGroup.lift f.ker g hker (e.symm (f I)) = _
    rw [he]
    rfl

def dualArtinMulEquiv (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ)
    (hsurj : Function.Surjective (φ.comp (𝔪.coprimeSubgroup).subtype)) :
    (Gal(L/K) →* ℂˣ) ≃* 𝔪.artinCharacters L φ :=
  MulEquiv.ofBijective (dualArtin 𝔪 L φ hφ) (dualArtin_bijective 𝔪 L φ hφ hsurj)

theorem dualArtinMulEquiv_apply (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ)
    (hsurj : Function.Surjective (φ.comp (𝔪.coprimeSubgroup).subtype))
    (ξ : Gal(L/K) →* ℂˣ) (I : 𝔪.coprimeSubgroup) :
    (dualArtinMulEquiv 𝔪 L φ hφ hsurj ξ : DirichletChar K 𝔪) (RayClassGroup.mk 𝔪 I) =
      ξ (φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) := rfl

theorem dualArtinMulEquiv_symm_apply (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ)
    (hsurj : Function.Surjective (φ.comp (𝔪.coprimeSubgroup).subtype))
    (χ : 𝔪.artinCharacters L φ) (I : 𝔪.coprimeSubgroup) :
    (dualArtinMulEquiv 𝔪 L φ hφ hsurj).symm χ (φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) =
      (χ : DirichletChar K 𝔪) (RayClassGroup.mk 𝔪 I) := by
  rw [← dualArtinMulEquiv_apply 𝔪 L φ hφ hsurj
    ((dualArtinMulEquiv 𝔪 L φ hφ hsurj).symm χ) I, MulEquiv.apply_symm_apply]

theorem dualArtinMulEquiv_eq (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsFor L φ)
    (hsurj : Function.Surjective (φ.comp (𝔪.coprimeSubgroup).subtype))
    {e : (Gal(L/K) →* ℂˣ) ≃* 𝔪.artinCharacters L φ}
    (he : ∀ (ξ : Gal(L/K) →* ℂˣ) (I : 𝔪.coprimeSubgroup),
      (e ξ : DirichletChar K 𝔪) (RayClassGroup.mk 𝔪 I) =
        ξ (φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ))) :
    e = dualArtinMulEquiv 𝔪 L φ hφ hsurj := by
  apply MulEquiv.ext
  intro ξ
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective x
  exact he ξ I

end Modulus

end NumberField

open NumberField.Modulus
