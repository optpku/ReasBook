/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

open scoped NumberField
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

def IsHilbertClassField (K K₁ : Type u) [Field K] [NumberField K] [Field K₁] [NumberField K₁]
    [Algebra K K₁] : Prop :=
  IsAbelianGalois K K₁ ∧
    (∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 K₁) 𝔭.asIdeal) ∧
    IsUnramifiedAtInfinitePlaces K K₁ ∧
    ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L],
      IsAbelianGalois K L →
        (∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) →
        IsUnramifiedAtInfinitePlaces K L → ∃ f : L →ₐ[K] K₁, Function.Injective f

variable {K K₁ : Type u} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Algebra K K₁]

/-- The extension `K₁ : K` of a Hilbert class field is abelian Galois. -/
theorem IsHilbertClassField.isAbelianGalois (h : IsHilbertClassField K K₁) :
    IsAbelianGalois K K₁ :=
  h.1

/-- The extension `K₁ : K` of a Hilbert class field is unramified at every finite prime of `K`. -/
theorem IsHilbertClassField.isUnramifiedIn (h : IsHilbertClassField K K₁) :
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 K₁) 𝔭.asIdeal :=
  h.2.1

/-- The extension `K₁ : K` of a Hilbert class field is unramified at every infinite place of `K`. -/
theorem IsHilbertClassField.isUnramifiedAtInfinitePlaces (h : IsHilbertClassField K K₁) :
    IsUnramifiedAtInfinitePlaces K K₁ :=
  h.2.2.1

/-- Maximality of a Hilbert class field: every finite abelian extension `L : K` that is unramified
at every finite prime and at every infinite place embeds into `K₁` over `K`. -/
theorem IsHilbertClassField.exists_algHom (h : IsHilbertClassField K K₁)
    {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (hL : IsAbelianGalois K L)
    (hunr : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal)
    (hunr_infinite : IsUnramifiedAtInfinitePlaces K L) :
    ∃ f : L →ₐ[K] K₁, Function.Injective f :=
  h.2.2.2 _ hL hunr hunr_infinite

theorem isHilbertClassField_iff :
    IsHilbertClassField K K₁ ↔
      IsAbelianGalois K K₁ ∧
        (∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 K₁) 𝔭.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K K₁ ∧
        ∀ (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L],
          IsAbelianGalois K L →
            (∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal) →
            IsUnramifiedAtInfinitePlaces K L → ∃ f : L →ₐ[K] K₁, Function.Injective f :=
  Iff.rfl

end NumberField
