/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_145_Real
public import NumberFields_Keune_2023.Ch7.Theorem_7_145_Torsion
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberFieldText.Ch7

open scoped NumberField ComplexConjugate

variable {L : Type*} [Field L] [NumberField L]
  {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ L]

set_option maxHeartbeats 1600000 in
lemma cy_normgen (ζ : L) (hζ : IsPrimitiveRoot ζ m)
    (w w' : 𝓞 L) (hw : w ≠ 0) (hdiv : w ∣ w')
    (hstar : ∀ φ : L →+* ℂ, φ (w' : L) = conj (φ (w : L)))
    (φ : L →+* ℂ) :
    ∃ b : 𝓞 L, Ideal.span {b} = Ideal.span {w} ∧
      (conj (φ (b : L)) = φ (b : L) ∨
       φ ζ * conj (φ (b : L)) = φ (b : L) ∨
       φ ζ * conj (φ (b : L)) = -φ (b : L)) := by
  obtain ⟨u, rfl⟩ := hdiv
  have hwL : (w : L) ≠ 0 := by
    exact_mod_cast hw
  have hu : ∀ ψ : L →+* ℂ, ‖ψ (u : L)‖ = 1 := by
    intro ψ
    have hwψ : ψ (w : L) ≠ 0 := (map_ne_zero ψ).mpr hwL
    have he := congrArg (fun t : ℂ => ‖t‖) (hstar ψ)
    change ‖ψ ((w : L) * (u : L))‖ = ‖conj (ψ (w : L))‖ at he
    rw [map_mul, norm_mul, Complex.norm_conj] at he
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hwψ)
    rw [mul_one]
    exact he
  have hz0 : φ ζ ≠ 0 :=
    (map_ne_zero φ).mpr (hζ.ne_zero (NeZero.ne m))
  have hzunit : IsUnit hζ.toInteger :=
    hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne m)
  have hspan (n : ℕ) :
      Ideal.span {w * hζ.toInteger ^ n} = Ideal.span {w} := by
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact (show Associated w (w * hζ.toInteger ^ n) from
      ⟨(hzunit.pow n).unit, by rw [IsUnit.unit_spec]⟩).symm
  have hval (n : ℕ) :
      φ ((w * hζ.toInteger ^ n : 𝓞 L) : L) =
        φ (w : L) * φ ζ ^ n := by
    change φ ((w : L) * ζ ^ n) = _
    rw [map_mul, map_pow]
  have hconj (n : ℕ) :
      conj (φ ((w * hζ.toInteger ^ n : 𝓞 L) : L)) =
        φ (w : L) * φ (u : L) * (φ ζ ^ n)⁻¹ := by
    rw [hval, map_mul, map_pow, cy_conj ζ hζ φ, inv_pow]
    rw [← hstar φ]
    change φ ((w : L) * (u : L)) * _ = _
    rw [map_mul]
  obtain ⟨k, hk | hk | hk⟩ := cy_twist ζ hζ u hu
  · refine ⟨w * hζ.toInteger ^ k, hspan k, Or.inl ?_⟩
    rw [hconj, hval, hk, map_mul, map_pow]
    field_simp [hz0]
  · refine ⟨w * hζ.toInteger ^ (k + 1), hspan (k + 1),
      Or.inr (Or.inl ?_)⟩
    rw [hconj, hval, hk]
    simp only [map_mul, map_pow, pow_succ]
    field_simp [hz0]
  · refine ⟨w * hζ.toInteger ^ (k + 1), hspan (k + 1),
      Or.inr (Or.inr ?_)⟩
    rw [hconj, hval, hk]
    simp only [map_mul, map_neg, map_pow, pow_succ]
    field_simp [hz0]

set_option maxHeartbeats 1600000 in
lemma cy_dichotomy (z x y : ℂ) (hz : z ≠ z⁻¹) (hz0 : z ≠ 0)
    (hx : conj x = x) (hy : conj y = y) (hz' : conj z = z⁻¹)
    (h : conj (x + y * z) = x + y * z ∨
         z * conj (x + y * z) = x + y * z ∨
         z * conj (x + y * z) = -(x + y * z)) :
    y = 0 ∨ y = x ∨ y = -x := by
  have hz1 : z - 1 ≠ 0 := by
    intro e
    have he : z = 1 := sub_eq_zero.mp e
    simp [he] at hz
  have hzm1 : z + 1 ≠ 0 := by
    intro e
    have he : z = -1 := by linear_combination e
    simp [he] at hz
  have hmul : z * (x + y * z⁻¹) = z * x + y := by
    field_simp [hz0]
  simp only [map_add, map_mul, hx, hy, hz', hmul] at h
  rcases h with h | h | h
  · left
    have he : y * (z - z⁻¹) = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hz)
  · right
    left
    have he : (y - x) * (z - 1) = 0 := by
      linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hz1)
  · right
    right
    have he : (y + x) * (z + 1) = 0 := by
      linear_combination h
    have he' : y + x = 0 := (mul_eq_zero.mp he).resolve_right hzm1
    linear_combination he'

end NumberFieldText.Ch7
