/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordMagnitude
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionExpr

/-! One test and advance on consecutive integer levels. The comparison
uses the sign of b - a in a word wide enough for both the difference
and a + 1. The count includes two word readers, negation, framed
addition and sign testing. The final increment is charged only when
taken. Padding, the constant word, control and decoding are external. -/
namespace FlatnessBits.LevelStep
open Polynomial Binary FractionOps

theorem succ_size (a : ℤ) : EncodingSize.integer (a + 1) ≤ EncodingSize.integer a + 1 := by
  have h : (a + 1).natAbs.size ≤ a.natAbs.size + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self a.natAbs
    omega
  simp only [EncodingSize.integer_eq]
  omega

def width (a b : ℤ) := EncodingSize.integer a + EncodingSize.integer b

def run (a b : ℤ) : Option (Option ℤ × ℕ) := do
  let w := width a b
  let (x, t) ← load w a
  let (y, u) ← load w b
  let (z, v) ← WordMagnitude.neg x
  let (d, r) ← plus y z
  let (ok, s) ← SignBit.test d
  let total := t + u + v + r + s
  if ok.headD false then
    let (out, k) ← plus x (word w 1)
    return (some (decode out), total + k)
  else return (none, total)

def cost (a b : ℤ) :=
  let w := width a b
  let base := loadCost w a + loadCost w b + WordMagnitude.negCost w + plusCost w + (w + 3)
  if a ≤ b then base + plusCost w else base

theorem execution (a b : ℤ) :
    run a b = some ((if a ≤ b then some (a + 1) else none), cost a b) := by
  let w := width a b
  have ha : a.natAbs.size ≤ w := by simp only [w, width, EncodingSize.integer_eq]; omega
  have hb : b.natAbs.size ≤ w := by simp only [w, width, EncodingSize.integer_eq]; omega
  have hd : EncodingSize.integer (b + -a) ≤ w := by
    refine (FractionExpr.integer_add_max b (-a)).trans ?_
    simp only [w, width, EncodingSize.integer_eq, Int.natAbs_neg]
    omega
  have hs : EncodingSize.integer (a + 1) ≤ w := by
    refine (succ_size a).trans ?_
    simp only [w, width, EncodingSize.integer_eq]
    omega
  have he : 0 ≤ b + -a ↔ a ≤ b := by omega
  by_cases h : a ≤ b <;>
    simp [run, load_spec w a ha, load_spec w b hb, WordMagnitude.neg_all, plus_spec,
      SignBit.test_word w _ hd, he, h, decode_word w _ hs, cost, w]

theorem certified : ∃ p : Polynomial ℕ, ∀ a b : ℤ, ∃ t,
    run a b = some ((if a ≤ b then some (a + 1) else none), t) ∧
      t ≤ p.eval (EncodingSize.integer a + EncodingSize.integer b) := by
  refine ⟨6 * X * X + 22 * X + 21, fun a b ↦ ⟨_, execution a b, ?_⟩⟩
  change cost a b ≤ (6 * X * X + 22 * X + 21 : Polynomial ℕ).eval (width a b)
  have he : a.natAbs.size + b.natAbs.size + 2 = width a b := by
    simp only [width, EncodingSize.integer_eq]
    omega
  simp only [cost, loadCost, WordMagnitude.negCost, plusCost, WordFrame.budget,
    FrameAdder.budget, eval_add, eval_mul, eval_X, eval_ofNat, mul_assoc]
  split <;> omega

end FlatnessBits.LevelStep
