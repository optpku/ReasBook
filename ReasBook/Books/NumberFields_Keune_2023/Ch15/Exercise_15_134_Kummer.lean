/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

universe u v

open Polynomial

namespace NumberField

instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

structure IsKummerExtension (n : ℕ) (F : Type u) (E : Type v) [Field F] [Field E]
    [Algebra F E] : Prop where

  isAbelianGalois : IsAbelianGalois F E

  exponent_dvd : Monoid.exponent (E ≃ₐ[F] E) ∣ n

  primitiveRoots_nonempty : (primitiveRoots n F).Nonempty

attribute [mk_iff] IsKummerExtension

variable {n : ℕ} {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

theorem IsKummerExtension.exponent_dvd_iff_pow_eq_one :
    Monoid.exponent (E ≃ₐ[F] E) ∣ n ↔ ∀ σ : E ≃ₐ[F] E, σ ^ n = 1 :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one

theorem isKummerExtension_iff_pow_eq_one :
    IsKummerExtension n F E ↔ IsAbelianGalois F E ∧ (∀ σ : E ≃ₐ[F] E, σ ^ n = 1) ∧
      (primitiveRoots n F).Nonempty := by
  rw [isKummerExtension_iff, IsKummerExtension.exponent_dvd_iff_pow_eq_one]

theorem IsKummerExtension.ofExponentEq (h : Monoid.exponent (E ≃ₐ[F] E) = n)
    (hE : IsAbelianGalois F E) (hζ : (primitiveRoots n F).Nonempty) :
    IsKummerExtension n F E where
  isAbelianGalois := hE
  exponent_dvd := dvd_of_eq h
  primitiveRoots_nonempty := hζ

end NumberField
