/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_91_ContinuedFraction
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat

/-! # Proposition 4.44 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Rat

private theorem exists_digits_parity (r : ℚ) (p : ℕ) :
    ∃ (a : ℤ) (l : List ℤ), (1 < r → 0 < a) ∧ (∀ x ∈ l, 0 < x) ∧
      Real.cfEval (a :: l) 0 = (r : ℝ) ∧ (l.length + 1) % 2 = p % 2 := by
  by_cases hz : Int.fract r = 0
  · have hr : (⌊r⌋ : ℚ) = r := by simpa [hz] using Int.floor_add_fract r
    have hR : (⌊r⌋ : ℝ) = (r : ℝ) := by exact_mod_cast hr
    by_cases h : p % 2 = 1
    · refine ⟨⌊r⌋, [], ?_, by simp, ?_, by simp [h]⟩
      · intro hgt; rw [← hr] at hgt; exact_mod_cast (lt_trans zero_lt_one hgt)
      · simpa [Real.cfEval] using hR
    · refine ⟨⌊r⌋-1, [1], ?_, by simp, ?_, by simp; omega⟩
      · intro hgt; rw [← hr] at hgt; have hp : (1 : ℤ) < ⌊r⌋ := by exact_mod_cast hgt
        omega
      · simpa [Real.cfEval] using hR
  · let t := (Int.fract r)⁻¹
    have hf : 0 < Int.fract r := lt_of_le_of_ne (Int.fract_nonneg r) (Ne.symm hz)
    have ht : 1 < t := (one_lt_inv₀ hf).mpr (Int.fract_lt_one r)
    have hd : t.den < r.den := by
      rw [show t.den = _ from Rat.den_inv_of_ne_zero hz]
      have hn := Rat.num_lt_succ_floor_mul_den (Int.fract r)
      rw [Int.floor_fract, zero_add, one_mul, Rat.den_intFract] at hn
      have hs := Int.natAbs_of_nonneg (Rat.num_pos.mpr hf).le
      omega
    obtain ⟨a,l,ha,hl,he,hp⟩ := exists_digits_parity t (p+1)
    refine ⟨⌊r⌋, a::l, ?_, ?_, ?_, ?_⟩
    · intro hgt; exact (Int.le_floor.mpr (by exact_mod_cast hgt.le) : 1 ≤ ⌊r⌋)
    · simpa using And.intro (ha ht) hl
    · change (⌊r⌋ : ℝ) + (Real.cfEval (a :: l) 0)⁻¹ = _
      rw [he]
      simp only [t, Rat.cast_inv, inv_inv, Rat.cast_fract]
      simpa only [Rat.floor_cast] using Int.floor_add_fract (r : ℝ)
    · simp only [List.length_cons]; omega
termination_by r.den
decreasing_by exact hd

theorem exists_cfEval_eq_of_parity (r : ℚ) (p : ℕ) :
    ∃ a : List ℤ, a ≠ [] ∧ (∀ x ∈ a.tail, 0 < x) ∧ Real.cfEval a 0 = (r : ℝ) ∧
      a.length % 2 = p % 2  := by
  obtain ⟨a,l,_,hl,he,hp⟩ := exists_digits_parity r p
  exact ⟨a::l, List.cons_ne_nil _ _, hl, he, hp⟩

theorem exists_cfEval_eq (r : ℚ) :
    ∃ a : List ℤ, a ≠ [] ∧ (∀ x ∈ a.tail, 0 < x) ∧ Real.cfEval a 0 = (r : ℝ)  := by
  obtain ⟨l,hl,hpos,he,_⟩ := exists_cfEval_eq_of_parity r 0
  exact ⟨l,hl,hpos,he⟩

end Rat

namespace Real

theorem cfEval_append_sub_one_one (l : List ℤ) (x : ℤ) :
    cfEval (l ++ [x - 1, 1]) 0 = cfEval (l ++ [x]) 0  := by
  induction l with
  | nil => simp [cfEval]
  | cons a l ih =>
    change (a : ℝ) + (cfEval (l ++ [x - 1, 1]) 0)⁻¹ =
      (a : ℝ) + (cfEval (l ++ [x]) 0)⁻¹
    rw [ih]

end Real
