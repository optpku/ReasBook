/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Execute

/-! Concrete implementation of the controller's binary register operations.
The conversion is a representation relation for the proof. A register in
this implementation already contains the bit list. It is never converted to
a large Nat for a machine transition. Unary counters still use zero/succ. -/
namespace CuttingStockProblem.Cells820.Control

def word (x : ℕ) : List Bool :=
  if x = 0 then [] else decide (x%2 = 1) :: word (x/2)
termination_by x
decreasing_by omega

def bit : List Bool → ℕ
  | [] => 0
  | false::_ => 0
  | true::_ => 1

def write (b : ℕ) (l : List Bool) :=
  if b = 0 ∧ l = [] then [] else decide (b = 1) :: l

@[simp] theorem word_nil (x : ℕ) : word x = [] ↔ x = 0 := by
  rw [word]
  split <;> simp_all

@[simp] theorem tail_word (x : ℕ) : (word x).tail = word (x/2) := by
  by_cases h : x = 0
  · subst x; simp [show word 0 = [] from (word_nil 0).mpr rfl]
  · rw [word,if_neg h]; rfl

@[simp] theorem bit_word (x : ℕ) : bit (word x) = x%2 := by
  rw [word]
  split
  · subst x; rfl
  · by_cases h : x%2 = 1
    · simp [h,bit]
    · simp [bit,show x%2 = 0 by omega]

theorem write_word (x b : ℕ) (hb : b ≤ 1) :
    write b (word x) = word (2*x+b) := by
  unfold write
  conv_rhs => rw [word]
  simp only [word_nil,show (2*x+b)%2 = b by omega,show (2*x+b)/2 = x by omega]
  split <;> split <;> first | rfl | omega

/-- One local transition on two bit cells and a carry in {0,1}.
The quantity d is at most three. The output cons removes leading zeroes. -/
def ripple (x y : List Bool) (c : ℕ) : List Bool × ℕ :=
  if x = [] ∧ y = [] then (write c [],1)
  else
    let d := bit x + bit y + c
    let t := ripple x.tail y.tail (d/2)
    (write (d%2) t.1,t.2+1)
termination_by x.length+y.length
decreasing_by cases x <;> cases y <;> simp_all; omega

theorem ripple_eq (x y c : ℕ) (hc : c ≤ 1) :
    ripple (word x) (word y) c = (word (addBits x y c).1,(addBits x y c).2) := by
  induction x, y, c using addBits.induct with
  | case1 x y c h =>
    rw [ripple,addBits]
    simp only [word_nil,if_pos h]
    have h0 := write_word 0 c hc
    simpa [(word_nil 0).mpr rfl] using h0
  | case2 x y c h d ih =>
    rw [ripple,addBits]
    simp only [word_nil,if_neg h,tail_word,bit_word]
    rw [ih (by omega),write_word _ _ (by omega)]

def readMarks : List Bool → ℕ × ℕ
  | [] => (0,1)
  | b::l =>
    let t := readMarks l
    let r := push t.1 t.1
    (if b then r.1+1 else r.1,t.2+r.2+1)

theorem readMarks_eq (x : ℕ) : readMarks (word x) = marks x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [word,marks]
    split
    · rfl
    · rw [readMarks,ih _ (by omega)]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega

def readDepth : List Bool → ℕ × ℕ
  | [] | [_] => (1,1)
  | _::b::l => let t := readDepth (b::l); (t.1+1,t.2+1)

theorem readDepth_eq (x : ℕ) : readDepth (word x) = depth x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [depth]
    split
    · interval_cases x <;> simp [word,readDepth]
    · have hn : x ≠ 0 := by omega
      rw [word,if_neg hn,← ih (x/2) (by omega)]
      cases he : word (x/2) with
      | nil => have := (word_nil _).mp he; omega
      | cons b l => rfl

def sumWords : List (List Bool) → List Bool × ℕ
  | [] => ([],1)
  | x::l =>
    let t := sumWords l
    let r := ripple x t.1 0
    (r.1,r.2+t.2+1)

theorem sumWords_eq (l : List ℕ) :
    sumWords (l.map word) = (word (total l).1,(total l).2) := by
  induction l with
  | nil => simp [sumWords,total]
  | cons a l ih =>
    simp only [List.map_cons,sumWords,ih,total,ripple_eq _ _ _ (by decide : 0 ≤ 1)]


def halfWords (x y : List Bool) : List Bool × ℕ :=
  let r := ripple x y 0
  (r.1.tail,r.2+1)

theorem halfWords_eq (x y : ℕ) :
    halfWords (word x) (word y) = (word (half x y).1,(half x y).2) := by
  simp only [halfWords,ripple_eq _ _ _ (by decide : 0 ≤ 1),tail_word,half]

theorem advanceWord_eq (x : ℕ) :
    ripple (word x) [] 1 = (word (advance x).1,(advance x).2) := by
  simpa only [(word_nil 0).mpr rfl,advance] using ripple_eq x 0 1 le_rfl

def residualWord (m : ℕ) (x : List Bool) : ℕ × ℕ :=
  if m = 0 then (0,1)
  else
    let t := readMarks x
    let r := times t.1 m
    (r.1,t.2+r.2+1)

theorem residualWord_eq (m x : ℕ) : residualWord m (word x) = residual m x := by
  simp only [residualWord,residual,readMarks_eq]

end CuttingStockProblem.Cells820.Control
