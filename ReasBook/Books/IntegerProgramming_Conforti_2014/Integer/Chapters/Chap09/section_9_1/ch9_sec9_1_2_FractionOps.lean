/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordReader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFrame
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameAdder
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignBit

/-! Binary operations for unreduced rational expressions. The costs below
sum instruction receipts for conversion, framing, addition, doubling and
sign. Word selection, padding generation, concatenation and the control
of the multiplication loop are still performed by the host. -/
namespace FlatnessBits.FractionOps
open Binary

def load (w : ℕ) (z : ℤ) :=
  run WordReader.code (WordReader.input w z) (WordReader.budget w)

def loadCost (w : ℕ) (z : ℤ) := 2*w + z.natAbs.size + 4

theorem load_spec (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    load w z = some (word w z, loadCost w z) :=
  WordReader.exact_execution w z h

def plus (x y : Bits) : Option (Bits × ℕ) := do
  let (xs,t) ← run WordFrame.code x (WordFrame.budget x.length)
  let (z,u) ← run FrameAdder.code (xs ++ y) (FrameAdder.budget x.length)
  return (z,t+u)

def plusCost (w : ℕ) := WordFrame.budget w + FrameAdder.budget w

theorem plus_spec (w : ℕ) (x y : ℤ) :
    plus (word w x) (word w y) = some (word w (x+y), plusCost w) := by
  have h := FrameAdder.add_word w x y
  unfold FrameAdder.add at h
  unfold plus
  rw [WordFrame.execution]
  simp only [Option.bind_eq_bind, Option.bind_some, h]
  rw [word_length]
  rfl

def times := product plus double
def timesCost (w : ℕ) := w * (plusCost w + doubleCost w)

theorem times_spec (w : ℕ) (x y : ℤ) :
    times (word w x) (word w y) = some (word w (x*y), timesCost w) :=
  product_word (plus_spec w) (double_word w) x y

abbrev Pair := Bits × Bits × ℕ

def sumPair (x y : Pair) : Option Pair := do
  let (u,t) ← times x.1 y.2.1
  let (v,s) ← times y.1 x.2.1
  let (a,r) ← plus u v
  let (b,c) ← times x.2.1 y.2.1
  return (a,b,x.2.2 + y.2.2 + (t+s+r+c))

def diffPair (w : ℕ) (x y : Pair) : Option Pair := do
  let (u,t) ← times x.1 y.2.1
  let (v,s) ← times y.1 x.2.1
  let (neg,k) ← load w (-1)
  let (z,j) ← times v neg
  let (a,r) ← plus u z
  let (b,c) ← times x.2.1 y.2.1
  return (a,b,x.2.2 + y.2.2 + (t+s+k+j+r+c))

def mulPair (x y : Pair) : Option Pair := do
  let (a,t) ← times x.1 y.1
  let (b,s) ← times x.2.1 y.2.1
  return (a,b,x.2.2 + y.2.2 + (t+s))

def sumCost (w : ℕ) := timesCost w + timesCost w + plusCost w + timesCost w
def diffCost (w : ℕ) :=
  timesCost w + timesCost w + loadCost w (-1) + timesCost w + plusCost w + timesCost w
def mulCost (w : ℕ) := timesCost w + timesCost w

theorem sum_spec (w : ℕ) (a b c d : ℤ) (t s : ℕ) :
    sumPair (word w a,word w b,t) (word w c,word w d,s) =
      some (word w (a*d+c*b),word w (b*d),t+s+sumCost w) := by
  simp only [sumPair,times_spec,plus_spec,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem diff_spec (w : ℕ) (a b c d : ℤ) (t s : ℕ) (hw : 1 ≤ w) :
    diffPair w (word w a,word w b,t) (word w c,word w d,s) =
      some (word w (a*d+c*b*(-1)),word w (b*d),t+s+diffCost w) := by
  have hl := load_spec w (-1) (by exact hw)
  simp only [diffPair,times_spec,plus_spec,hl,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem mul_spec (w : ℕ) (a b c d : ℤ) (t s : ℕ) :
    mulPair (word w a,word w b,t) (word w c,word w d,s) =
      some (word w (a*c),word w (b*d),t+s+mulCost w) := by
  simp only [mulPair,times_spec,Option.bind_eq_bind,Option.bind_some]
  rfl

end FlatnessBits.FractionOps
