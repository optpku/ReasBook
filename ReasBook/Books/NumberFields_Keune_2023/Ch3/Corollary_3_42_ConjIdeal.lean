/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

namespace NumberField

namespace Quadratic

universe u

variable {K : Type u} [Field K] [CharZero K]

def conjIdeal (σ : K ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰) : (Ideal (𝓞 K))⁰ :=
  ⟨Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (I : Ideal (𝓞 K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
        ((Ideal.map_eq_bot_iff_of_injective
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).mp h)⟩

/-- Unfolding companion for `NumberField.Quadratic.conjIdeal`: the conjugate ideal is the image of
`I` under `Ideal.map` along the ring equivalence `𝓞 K ≃+* 𝓞 K` induced by `σ`. -/
theorem conjIdeal_def (σ : K ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰) :
    (conjIdeal σ I : Ideal (𝓞 K)) =
      Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (I : Ideal (𝓞 K)) := rfl

/-- Conjugation of ideals is multiplicative: `(𝔞 * 𝔟)' = 𝔞' * 𝔟'`, so
`NumberField.Quadratic.conjIdeal σ` is a monoid homomorphism of the monoid `𝕀⁺(K)` of nonzero
ideals. -/
theorem conjIdeal_mul (σ : K ≃ₐ[ℚ] K) (I J : (Ideal (𝓞 K))⁰) :
    conjIdeal σ (I * J) = conjIdeal σ I * conjIdeal σ J := by
  apply Subtype.ext
  exact Ideal.map_mul _ _ _

/-- Conjugation of ideals is involutive along an involutive automorphism: if `σ (σ x) = x` for all
`x`, then `(𝔞')' = 𝔞`.  For the nontrivial Galois conjugation of a quadratic field this says that
`𝔞 ↦ 𝔞'` is an involution of `𝕀⁺(K)`. -/
theorem conjIdeal_involutive (σ : K ≃ₐ[ℚ] K) (hσ : ∀ x, σ (σ x) = x) (I : (Ideal (𝓞 K))⁰) :
    conjIdeal σ (conjIdeal σ I) = I := by
  apply Subtype.ext
  let f := (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
  have hf : f.comp f = RingHom.id (𝓞 K) :=
    RingHom.ext fun x ↦ Subtype.ext (hσ (x : K))
  change Ideal.map f (Ideal.map f (I : Ideal (𝓞 K))) = _
  rw [Ideal.map_map f f, hf, Ideal.map_id]

end Quadratic

end NumberField
