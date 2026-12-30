/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireJoin
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackAdd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackWords
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackMask
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionOps

/-! Charge the multiplier reversal, the zero seed, operand selection
and the framed addend join in the fixed-width textbook multiplication.
The mask restores its input after each pass. Stack staging is external. -/
namespace FlatnessBits.StackProduct
open Binary ProgramChain

def code : Program :=
  [.pop false 7 1 3, .pop true 6 2 2, .emit false 1, .pop true 6 4 5,
   .emit false 3, .emit true 3, .halt]

def pick (b : Bool) (xs : Bits) := if b then xs else List.replicate xs.length false

theorem copy (b : Bool) (xs acc : Bits) :
    execute code (2 * xs.length + 2) ⟨if b then 3 else 1, [], xs, acc⟩ =
      some (acc.reverse ++ pick b xs, 2 * xs.length + 2) := by
  induction xs generalizing acc with
  | nil => cases b <;> simp [pick] <;> rfl
  | cons x xs ih =>
    have hs : Steps code ⟨if b then 3 else 1, [], x :: xs, acc⟩
        ⟨if b then 3 else 1, [], xs, (b && x) :: acc⟩ 2 := by
      cases b <;> cases x <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons, show 2 * (xs.length + 1) + 2 = 2 * xs.length + 2 + 2 by omega]
    have hp : pick b (x :: xs) = (b && x) :: pick b xs := by
      cases b <;> simp [pick, List.replicate_succ]
    rw [hp]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hs (ih _)

def select (b : Bool) (xs : Bits) :=
  IndexedCode.loop code.toArray (2 * xs.length + 3) ⟨0, [b], xs, []⟩ 0

theorem selected (b : Bool) (xs : Bits) :
    select b xs = some (pick b xs, 2 * xs.length + 3) := by
  have hs : Steps code ⟨0, [b], xs, []⟩ ⟨if b then 3 else 1, [], xs, []⟩ 1 := by
    cases b <;> exact step rfl rfl stop
  rw [select, IndexedCode.simulation, hs (copy b xs [])]
  simp

def plus := StackAdd.add

def addCost (w : ℕ) := 7 * w + 2 * w + 8 + FrameAdder.budget w

theorem plus_word (w : ℕ) (x y : ℤ) :
    plus (word w x) (word w y) = some (word w (x + y), addCost w) :=
  StackAdd.execution w x y

def shift := StackWords.shift

theorem shift_word (w : ℕ) (x : ℤ) :
    shift (word w x) = some (word w (2 * x), doubleCost w) :=
  StackWords.shift_word w x

theorem kept (b : Bool) (xs : Bits) :
    StackMask.run b xs = some (pick b xs, xs, 5 * xs.length + 3) :=
  StackMask.execution b xs

def scan (y : Bits) : Bits → Bits → ℕ → Option (Bits × ℕ)
  | [], acc, c => some (acc, c)
  | b :: bs, acc, c => do
    let (a, t) ← shift acc
    let (u, next, j) ← StackMask.run b y
    let (v, d) ← plus a u
    scan next bs v (c + t + j + d)

def perBit (w : ℕ) := doubleCost w + (5 * w + 3) + addCost w

theorem zeros (w : ℕ) : List.replicate w false = word w 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [word, List.replicate_succ, ih, low]

theorem pick_word (w : ℕ) (b : Bool) (y : ℤ) :
    pick b (word w y) = word w (if b then y else 0) := by
  cases b <;> simp [pick, word_length, zeros]

theorem scan_word (w j : ℕ) (x y : ℤ) (tail : Bits) (c : ℕ) :
    ∃ z : ℤ, scan (word w y) ((word j x).reverse ++ tail) (word w 0) c =
      scan (word w y) tail (word w (x * y + 2 ^ j * z)) (c + j * perBit w) := by
  induction j generalizing x tail with
  | zero => exact ⟨-(x * y), by simp [word]⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih (x / 2) (low x :: tail)
    refine ⟨z, ?_⟩
    rw [word, List.reverse_cons, List.append_assoc, List.singleton_append, hz, scan]
    simp only [shift_word, kept, pick_word, word_length, Option.bind_eq_bind,
      Option.bind_some, plus_word]
    have h : 2 * (x / 2 * y + 2 ^ j * z) + (if low x then y else 0) =
        x * y + 2 ^ (j + 1) * z := by
      have hh : (if low x then y else 0) = (x % 2) * y := by
        by_cases e : x % 2 = 1
        · simp [low, e]
        · simp [low, show x % 2 = 0 by omega]
      rw [hh]
      calc
        _ = (2 * (x / 2) + x % 2) * y + 2 ^ (j + 1) * z := by ring
        _ = _ := by rw [show 2 * (x / 2) + x % 2 = x by omega]
    rw [h, Nat.succ_mul j]
    congr 1
    simp only [Nat.add_assoc, perBit]

def run (x y : Bits) : Option (Bits × ℕ) := do
  let (xs, t) := WireJoin.move x [] 0
  let (zero, next, u) ← StackMask.run false y
  scan next xs zero (t + u)

def cost (w : ℕ) := 4 * w + 3 + (5 * w + 3) + w * perBit w

theorem execution (w : ℕ) (x y : ℤ) :
    run (word w x) (word w y) = some (word w (x * y), cost w) := by
  simp only [run, WireJoin.move_eq, kept, pick_word, word_length, List.length_nil,
    Nat.zero_add, Nat.mul_zero, Nat.add_zero, List.append_nil, Option.bind_eq_bind,
    Option.bind_some, Bool.false_eq_true, if_false]
  obtain ⟨z, hz⟩ := scan_word w w x y [] (4 * w + 3 + (5 * w + 3))
  rw [List.append_nil, word_add_period, scan] at hz
  exact hz

theorem overhead (w : ℕ) :
    cost w = FractionOps.timesCost w + 11 * w * w + 17 * w + 6 := by
  unfold cost perBit addCost FractionOps.timesCost FractionOps.plusCost WordFrame.budget
  ring

end FlatnessBits.StackProduct
