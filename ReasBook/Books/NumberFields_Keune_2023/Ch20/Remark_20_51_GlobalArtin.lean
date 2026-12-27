/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassSystem
public import NumberFields_Keune_2023.Ch13.Remark_13_113
public import NumberFields_Keune_2023.Ch18.Example_18_161
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

def IsGlobalArtinAtFiniteLayers
    (e : Modulus.rayClassLimit K ≃* Gal(maximalAbelianExtension K/K)) : Prop :=
  ∀ (E : IntermediateField K (maximalAbelianExtension K)) [NumberField E]
    [FiniteDimensional K E] [IsAbelianGalois K E],
    (∃ (m : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(E/K)),
      m.IsArtinMapFor E φ) ∧
    ∀ (m : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(E/K)),
      m.IsArtinMapFor E φ →
      ∀ (x : Modulus.rayClassLimit K) (a : m.coprimeSubgroup),
        Modulus.rayClassLimit.proj m x = Modulus.RayClassGroup.mk m a →
          AlgEquiv.restrictNormalHom E (e x) = φ a.val

structure GlobalArtinIsomorphism (K : Type u) [Field K] [NumberField K] where
  toMulEquiv : Modulus.rayClassLimit K ≃* Gal(maximalAbelianExtension K/K)
  finiteLayers : IsGlobalArtinAtFiniteLayers toMulEquiv

def GlobalArtinIsomorphism.ofData
    (e : Modulus.rayClassLimit K ≃* Gal(maximalAbelianExtension K/K))
    (h : IsGlobalArtinAtFiniteLayers e) : GlobalArtinIsomorphism K :=
  ⟨e, h⟩

@[simp]
theorem GlobalArtinIsomorphism.toMulEquiv_ofData
    (e : Modulus.rayClassLimit K ≃* Gal(maximalAbelianExtension K/K))
    (h : IsGlobalArtinAtFiniteLayers e) :
    (GlobalArtinIsomorphism.ofData e h).toMulEquiv = e :=
  rfl

section ArithmeticFiniteLayer

variable (K E : Type u) [Field K] [NumberField K] [Field E] [NumberField E]
  [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]

def arithmeticArtinModulus : Modulus K :=
  ArtinAtModulus.extensionConductorViaNormCharacters K E

end ArithmeticFiniteLayer

open CategoryTheory

abbrev GlobalArtinLayer (K : Type u) [Field K] :=
  FiniteGaloisIntermediateField K (maximalAbelianExtension K)

noncomputable def GlobalArtinIsomorphism.reduction (e : GlobalArtinIsomorphism K)
    (𝔪 : Modulus K) : Gal(maximalAbelianExtension K/K) →* 𝔪.RayClassGroup :=
  (Modulus.rayClassLimit.proj 𝔪).comp e.toMulEquiv.symm.toMonoidHom

end NumberField
