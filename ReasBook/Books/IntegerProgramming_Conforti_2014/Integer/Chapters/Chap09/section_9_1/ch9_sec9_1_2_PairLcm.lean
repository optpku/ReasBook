/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordReduce
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Least common multiple of two positive denominators. The product and
gcd words feed the divider directly. The subtotal counts bit instructions,
excluding host word preparation, decoding and control. -/
namespace FlatnessBits.PairLcm
open Binary Polynomial

def width (a b : ℕ) := a.size + b.size + 1

def run (a b : ℕ) : Option (ℕ × ℕ) := do
  let w := width a b
  let x := word w a
  let y := word w b
  let (z,t) ← multiply x y
  let (g,u) ← WordGcd.run x y
  let (q,_,v) ← WordDivision.run z g
  return ((decode q).toNat,t+u+v)

def cost (a b : ℕ) :=
  let w := width a b
  mulCost w + WordGcd.cost w a b + WordDivision.cost w

theorem product_size (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem size (a b : ℕ) : (Nat.lcm a b).size ≤ a.size + b.size :=
  (Nat.size_le_size (Nat.div_le_self (a*b) (Nat.gcd a b))).trans (product_size a b)

theorem execution (a b : ℕ) (hb : b ≠ 0) :
    run a b = some (Nat.lcm a b,cost a b) := by
  let w := width a b
  have ha' : a.size + 1 ≤ w := by unfold w width; omega
  have hb' : b.size + 1 ≤ w := by unfold w width; omega
  have hz : (a*b).size + 1 ≤ w := Nat.succ_le_succ (product_size a b)
  have hg := Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hb)
  have hw : (Nat.gcd a b).size + 1 ≤ w :=
    le_trans (Nat.succ_le_succ (Nat.size_le_size
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.gcd_dvd_right a b)))) hb'
  have hm := multiply_word w a b
  rw [← Nat.cast_mul] at hm
  simp only [run,← show w = width a b from rfl,hm,WordGcd.execution w a b ha' hb',
    WordDivision.execution w (a*b) (Nat.gcd a b) hz hw hg.ne',Option.bind_eq_bind,
    Option.bind_some,WordReduce.quotient _ _ _ hz]
  rfl

noncomputable def limit : Polynomial ℕ :=
  (X*((6*X+3)+(2*X+2)) + WordGcd.limit + WordGcd.division).comp (X+1)

theorem bound (a b : ℕ) : cost a b ≤ limit.eval (a.size + b.size) := by
  simp only [cost,limit,eval_comp,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,
    WordGcd.division_eval,mulCost,addCost,doubleCost,width]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (WordGcd.bound_word _ _ _ (by omega)) _) _

theorem certified : ∃ p : Polynomial ℕ, ∀ (a b : ℕ), a ≠ 0 → b ≠ 0 →
    ∃ t, run a b = some (Nat.lcm a b,t) ∧ t ≤ p.eval (a.size + b.size) :=
  ⟨limit,fun a b _ hb ↦ ⟨cost a b,execution a b hb,bound a b⟩⟩

end FlatnessBits.PairLcm
