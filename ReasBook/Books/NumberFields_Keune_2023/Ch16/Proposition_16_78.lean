/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Exercise_16_76_TwoAdicSymbol

/-! # Proposition 16.47 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

theorem quadraticHilbertSymbol_two_odd_integer_formulas
    (a b : ℤ) (ha : Odd a) (hb : Odd b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    quadraticHilbertSymbol 2 (rationalUnitOfInt a ha0) (rationalUnitOfInt b hb0) =
      (-1 : ℤˣ) ^ (((a - 1) / 2) * ((b - 1) / 2)) ∧
    quadraticHilbertSymbol 2 (rationalUnitOfInt (-1) (by decide)) (rationalUnitOfInt b hb0) =
      (-1 : ℤˣ) ^ ((b - 1) / 2) ∧
    quadraticHilbertSymbol 2 (rationalUnitOfInt 2 (by decide)) (rationalUnitOfInt b hb0) =
      (-1 : ℤˣ) ^ ((b ^ 2 - 1) / 8) := by
  have hv (t : ℤ) (ht0 : t ≠ 0) (ht : Odd t) :
      quadraticHilbertSymbolTwoExponent (rationalUnitOfInt t ht0) = 0 := by
    rw [quadraticHilbertSymbolTwoExponent, rationalUnitOfInt_val, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (by rcases ht with ⟨k,hk⟩; omega)]
    rfl
  have hu (t : ℤ) (ht0 : t ≠ 0) (ht : Odd t) :
      quadraticHilbertSymbolTwoUnitPart (rationalUnitOfInt t ht0) = t := by
    unfold quadraticHilbertSymbolTwoUnitPart
    rw [hv t ht0 ht, rationalUnitOfInt_val]
    simp
  have h2v : quadraticHilbertSymbolTwoExponent (rationalUnitOfInt 2 (by decide)) = 1 := by
    rw [quadraticHilbertSymbolTwoExponent, rationalUnitOfInt_val, padicValRat.of_int]
    exact_mod_cast (padicValInt.self (p := 2) (by decide))
  have h2u : quadraticHilbertSymbolTwoUnitPart (rationalUnitOfInt 2 (by decide)) = 1 := by
    unfold quadraticHilbertSymbolTwoUnitPart
    rw [h2v, rationalUnitOfInt_val]
    decide
  refine ⟨?_, ?_, ?_⟩
  · simp [quadraticHilbertSymbol, hu a ha0 ha, hu b hb0 hb, hv a ha0 ha, hv b hb0 hb]
  · rw [quadraticHilbertSymbol, if_pos rfl, hu (-1) (by decide) (by decide), hu b hb0 hb,
      hv (-1) (by decide) (by decide), hv b hb0 hb]
    norm_num
    have h := (inv_zpow' (-1 : ℤˣ) ((b - 1) / 2)).symm
    rw [show ((-1 : ℤˣ)⁻¹) = -1 by decide] at h
    exact h
  · simp [quadraticHilbertSymbol, h2u, h2v, hu b hb0 hb, hv b hb0 hb]

end NumberField
