/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
open scoped NumberField ComplexConjugate

namespace NumberFieldText.Ch7

variable {L : Type*} [Field L] [NumberField L] {m : ℕ} [NeZero m]

set_option maxHeartbeats 1600000 in
lemma cy_conj (ζ : L) (hζ : IsPrimitiveRoot ζ m) (φ : L →+* ℂ) :
    conj (φ ζ) = (φ ζ)⁻¹ := by
  have hp : (φ ζ) ^ m = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  have hn : ‖φ ζ‖ = 1 := by
    exact Complex.norm_eq_one_of_pow_eq_one hp (NeZero.ne m)
  have hz : φ ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  simp

set_option maxHeartbeats 1600000 in
lemma cy_real (ζ : L) (hζ : IsPrimitiveRoot ζ m) (φ : L →+* ℂ)
    (x : L) (hx : x ∈ IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L)) :
    conj (φ x) = φ x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      obtain rfl : y = ζ + ζ⁻¹ := Set.mem_singleton_iff.mp hy
      rw [map_add, map_inv₀, map_add, map_inv₀, cy_conj ζ hζ φ, inv_inv,
        add_comm]
  | algebraMap q =>
      simp
  | add x y hx hy ihx ihy =>
      rw [map_add, map_add, ihx, ihy]
  | inv x hx ih =>
      rw [map_inv₀, map_inv₀, ih]
  | mul x y hx hy ihx ihy =>
      rw [map_mul, map_mul, ihx, ihy]

lemma cy_base (ζ : L) (hζ : IsPrimitiveRoot ζ m) (φ : L →+* ℂ)
    (a : 𝓞 (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L))) :
    conj (φ ((algebraMap
      (𝓞 (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L)))
      (𝓞 L) a : 𝓞 L) : L)) =
    φ ((algebraMap
      (𝓞 (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L)))
      (𝓞 L) a : 𝓞 L) : L) := by
  exact cy_real ζ hζ φ a.val.val a.val.property

set_option maxHeartbeats 1600000 in
lemma cy_trace (ζ : L) (hζ : IsPrimitiveRoot ζ m) :
    ∃ t : 𝓞 (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L)),
      hζ.toInteger * hζ.toInteger =
        algebraMap (𝓞 (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L)))
          (𝓞 L) t * hζ.toInteger - 1 := by
  have hz : ζ ≠ 0 := by
    intro h
    have hp := hζ.pow_eq_one
    rw [h, zero_pow (NeZero.ne m)] at hp
    exact zero_ne_one hp
  have hi : IsIntegral ℤ (ζ + ζ⁻¹) := by
    have hi₁ : IsIntegral ℤ ζ := hζ.toInteger.property
    have hi₂ : IsIntegral ℤ ζ⁻¹ := hζ.inv.toInteger.property
    exact hi₁.add hi₂
  let s : IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L) :=
    ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hs : IsIntegral ℤ s := by
    apply (isIntegral_algebraMap_iff
      (algebraMap (IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set L)) L).injective).mp
    exact hi
  refine ⟨⟨s, hs⟩, ?_⟩
  apply Subtype.ext
  change ζ * ζ = (ζ + ζ⁻¹) * ζ - 1
  rw [add_mul, inv_mul_cancel₀ hz, add_sub_cancel_right]

end NumberFieldText.Ch7
