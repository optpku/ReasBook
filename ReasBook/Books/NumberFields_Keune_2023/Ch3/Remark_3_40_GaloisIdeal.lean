/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

namespace NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

def idealMapAut (σ : K ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰) : (Ideal (𝓞 K))⁰ :=
  ⟨Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (I : Ideal (𝓞 K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
        ((Ideal.map_eq_bot_iff_of_injective
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv).injective).mp h)⟩

/-- Unfolding companion for `NumberField.idealMapAut`: the conjugate ideal is the image of `I` under
`Ideal.map` along the ring equivalence `𝓞 K ≃+* 𝓞 K` induced by `σ`. -/
theorem idealMapAut_def (σ : K ≃ₐ[ℚ] K) (I : (Ideal (𝓞 K))⁰) :
    (idealMapAut σ I : Ideal (𝓞 K)) =
      Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (I : Ideal (𝓞 K)) := rfl

/-- `NumberField.idealMapAut` respects the monoid structure of the nonzero ideals: conjugation is
multiplicative, `σ(𝔞 * 𝔟) = σ(𝔞) * σ(𝔟)`. -/
theorem idealMapAut_mul (σ : K ≃ₐ[ℚ] K) (I J : (Ideal (𝓞 K))⁰) :
    idealMapAut σ (I * J) = idealMapAut σ I * idealMapAut σ J := by
  apply Subtype.ext
  exact Ideal.map_mul _ _ _

/-- `NumberField.idealMapAut` fixes the unit ideal: `σ(𝓞 K) = 𝓞 K`. -/
theorem idealMapAut_one (σ : K ≃ₐ[ℚ] K) : idealMapAut σ 1 = 1 := by
  apply Subtype.ext
  change Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) (1 : Ideal (𝓞 K)) = 1
  simp only [Ideal.one_eq_top, Ideal.map_top]

theorem span_absNorm_eq_prod_idealMapAut [IsGalois ℚ K] (I : (Ideal (𝓞 K))⁰) :
    Ideal.span {(Ideal.absNorm (I : Ideal (𝓞 K)) : 𝓞 K)} =
      ∏ σ : Gal(K/ℚ), (idealMapAut (σ : K ≃ₐ[ℚ] K) I : Ideal (𝓞 K)) := by
  classical
  let A := (I : Ideal (𝓞 K))
  let J := ∏ σ : Gal(K/ℚ), (idealMapAut σ I : Ideal (𝓞 K))
  let P := Ideal.span {(A.absNorm : 𝓞 K)}
  change P = J
  have hle : P ≤ J := by
    have hN : P = (Ideal.relNorm ℤ A).map (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.relNorm_int, Ideal.map_span, Set.image_singleton, map_natCast]
    rw [hN, Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have he : algebraMap ℤ (𝓞 K) (Algebra.intNorm ℤ (𝓞 K) x) =
        ∏ σ : Gal(K/ℚ), RingOfIntegers.mapRingEquiv σ.toRingEquiv x := by
      apply Subtype.ext
      rw [Algebra.intNorm_eq_norm]
      change algebraMap ℤ K (Algebra.norm ℤ x) = _
      rw [IsScalarTower.algebraMap_apply ℤ ℚ K]
      change algebraMap ℚ K (Algebra.norm ℤ x : ℚ) = _
      rw [Algebra.coe_norm_int,
        Algebra.norm_eq_prod_automorphisms]
      change _ = (algebraMap (𝓞 K) K) _
      rw [map_prod]
      rfl
    change algebraMap ℤ (𝓞 K) (Algebra.intNorm ℤ (𝓞 K) x) ∈ J
    rw [he]
    exact Ideal.prod_mem_prod fun σ _ ↦ Ideal.mem_map_of_mem _ hx
  have hconj (σ : Gal(K/ℚ)) : (idealMapAut σ I : Ideal (𝓞 K)).absNorm = A.absNorm := by
    change Nat.card (𝓞 K ⧸ (idealMapAut σ I : Ideal (𝓞 K))) = Nat.card (𝓞 K ⧸ A)
    exact Nat.card_congr (Ideal.quotientEquiv A _ (RingOfIntegers.mapRingEquiv σ.toRingEquiv) rfl).symm.toEquiv
  have hJ : J.absNorm = A.absNorm ^ Module.finrank ℚ K := by
    simp only [J, map_prod, hconj, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have hEq : P.absNorm = J.absNorm := by
    rw [hJ, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hJpos : 0 < J.absNorm := hJ ▸ pow_pos (Ideal.absNorm_pos_of_nonZeroDivisors I) _
  obtain ⟨D, hD⟩ := Ideal.dvd_iff_le.mpr hle
  have hmul := congrArg Ideal.absNorm hD
  rw [map_mul, hEq] at hmul
  have hOne : D.absNorm = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hJpos
    simpa using hmul.symm
  rw [hD, Ideal.absNorm_eq_one_iff.mp hOne, ← Ideal.one_eq_top, mul_one]

end NumberField
