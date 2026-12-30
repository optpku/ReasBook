/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Reference [171], Theorem 1. Embed the integer widths into the
unit-capacity model. No computation-time theorem is used. -/
namespace CuttingStockProblem.Reference

variable {m : ℕ} (p : CuttingStockProblem m)

/-- The demand stays unchanged. When W = 0 there is no coordinate
at which the quotient could have a zero denominator. -/
def sizes (i : Fin m) : ℚ := (p.width i : ℚ) / p.stockWidth

def Fits (s : Fin m → ℚ) (x : Fin m → ℕ) : Prop :=
  (∑ i, s i * (x i : ℚ)) ≤ 1

theorem stock_pos (i : Fin m) : 0 < p.stockWidth :=
  (p.width_pos i).trans_le (p.width_le_stockWidth i)

theorem no_types (h : p.stockWidth = 0) : m = 0 := by
  by_contra hm
  exact (stock_pos p ⟨0,Nat.pos_of_ne_zero hm⟩).ne' h

theorem sizes_range (i : Fin m) : 0 < sizes p i ∧ sizes p i ≤ 1 := by
  have hw : (0 : ℚ) < p.stockWidth := by exact_mod_cast stock_pos p i
  exact ⟨div_pos (by exact_mod_cast p.width_pos i) hw,
    (div_le_one hw).mpr (by exact_mod_cast p.width_le_stockWidth i)⟩

theorem pattern_iff (x : Fin m → ℕ) :
    Fits (sizes p) x ↔ x ∈ cutting_patterns p.stockWidth p.width := by
  rw [mem_cutting_patterns_iff]
  rcases eq_or_ne p.stockWidth 0 with h|h
  · haveI : IsEmpty (Fin m) := by rw [no_types p h]; infer_instance
    simp [Fits]
  have hw : (0 : ℚ) < p.stockWidth := by exact_mod_cast Nat.pos_of_ne_zero h
  simp only [Fits,sizes,div_mul_eq_mul_div,← Finset.sum_div,div_le_one hw]
  exact_mod_cast Iff.rfl

/-- A bijection that leaves each integral production vector unchanged. -/
def rollEquiv : p.Roll ≃ {x // Fits (sizes p) x} where
  toFun x := ⟨x.val,(pattern_iff p x.val).mpr x.property⟩
  invFun x := ⟨x.val,(pattern_iff p x.val).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Delta is the maximum of the reduced denominators and multiplicities.
We extend the maximum of the empty list of natural numbers by zero. -/
def delta (s : Fin m → ℚ) (a : Fin m → ℕ) :=
  max (Finset.univ.sup fun i => (s i).den) (Finset.univ.sup a)

theorem denominator (i : Fin m) :
    (sizes p i).den = p.stockWidth / Nat.gcd (p.width i) p.stockWidth := by
  have hw := (stock_pos p i).ne'
  unfold sizes
  rw [← Int.cast_natCast, ← Int.cast_natCast (R := ℚ) p.stockWidth,
    ← Rat.divInt_eq_div, Rat.den_divInt]
  simp [hw,Int.gcd,Nat.gcd_comm]

theorem denominator_dvd (i : Fin m) : (sizes p i).den ∣ p.stockWidth := by
  rw [denominator]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

theorem denominator_le (i : Fin m) : (sizes p i).den ≤ p.stockWidth :=
  Nat.le_of_dvd (stock_pos p i) (denominator_dvd p i)

theorem denominator_eq_iff (i : Fin m) :
    (sizes p i).den = p.stockWidth ↔ Nat.Coprime (p.width i) p.stockWidth := by
  rw [denominator,Nat.Coprime]
  have h := Nat.gcd_pos_of_pos_right (p.width i) (stock_pos p i)
  constructor
  · intro he
    by_contra hn
    exact (Nat.div_lt_self (stock_pos p i) (show 1 < Nat.gcd (p.width i) p.stockWidth by
      omega)).ne he
  · intro he
    rw [he,Nat.div_one]

end CuttingStockProblem.Reference
