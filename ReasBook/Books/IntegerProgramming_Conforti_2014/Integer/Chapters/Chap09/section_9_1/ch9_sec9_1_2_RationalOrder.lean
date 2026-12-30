/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignBit

/-! Exact comparison of two signed fractions. Arithmetic uses only binary
words after framing. Counts sum the actual add, double and sign-machine
receipts. They exclude the outer loop, framing and host data access. -/
namespace FlatnessBits.RationalOrder
open Binary

def width (x y : ℚ) : ℕ := EncodingSize.rational x + EncodingSize.rational y + 2

def difference (x y : ℚ) : ℤ := y.num * x.den + (x.num * y.den) * (-1)

theorem fits (x y : ℚ) : EncodingSize.integer (difference x y) ≤ width x y := by
  rw [difference, mul_neg_one]
  have h := RestoreSize.integer_add (y.num * (x.den : ℤ)) (-(x.num * (y.den : ℤ)))
  have hl := RestoreSize.integer_mul y.num x.den
  have hr := RestoreSize.integer_mul x.num y.den
  simp only [width, EncodingSize.rational_eq, EncodingSize.integer_eq, Int.natAbs_neg,
    Int.natAbs_natCast] at h hl hr ⊢
  omega

theorem order (x y : ℚ) : 0 ≤ difference x y ↔ x ≤ y := by
  have hx : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have hy : 0 < (y.den : ℤ) := by exact_mod_cast y.den_pos
  have e := Rat.divInt_le_divInt (a := x.num) (c := y.num) hx hy
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at e
  rw [difference, mul_neg_one, ← sub_eq_add_neg, sub_nonneg, e]

def compareWords (xn xd yn yd minus : Bits) : Option (Bits × ℕ) := do
  let (a,t₁) ← multiply yn xd
  let (b,t₂) ← multiply xn yd
  let (c,t₃) ← multiply b minus
  let (z,t₄) ← add a c
  let (v,t₅) ← SignBit.test z
  return (v,t₁ + t₂ + t₃ + t₄ + t₅)

def le (x y : ℚ) :=
  let w := width x y
  compareWords (word w x.num) (word w x.den) (word w y.num) (word w y.den) (word w (-1))

def cost (w : ℕ) : ℕ := 24*w^2 + 22*w + 6

theorem execution (x y : ℚ) :
    le x y = some ([decide (x ≤ y)], cost (width x y)) := by
  have hs := SignBit.test_word _ _ (fits x y)
  simp only [order] at hs
  unfold difference at hs
  simp only [le, compareWords, multiply_word, add_word, Option.bind_eq_bind,
    Option.bind_some, hs, pure, Option.some.injEq, Prod.mk.injEq, true_and]
  unfold cost mulCost addCost doubleCost
  ring

end FlatnessBits.RationalOrder
