/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueWire
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueOutput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CursorEntry

/-! Structural evaluation of queue field concatenation. -/
namespace FlatnessBits.WireJoin

def right : Bits → Bits → ℕ → Bits × ℕ
  | [], acc, c => (acc.reverse, c + 2)
  | y :: ys, acc, c => right ys (y :: acc) (c + 2)

def left : Bits → Bits → Bits → ℕ → Bits × ℕ
  | [], ys, acc, c => right ys acc (c + 1)
  | x :: xs, ys, acc, c => left xs ys (x :: acc) (c + 2)

theorem right_eq (ys acc : Bits) (c : ℕ) :
    right ys acc c = (acc.reverse ++ ys, c + 2 * ys.length + 2) := by
  induction ys generalizing acc c with
  | nil => simp [right]
  | cons b bs ih =>
    rw [right, ih, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    congr 1
    omega

theorem result (xs ys acc : Bits) (c : ℕ) :
    left xs ys acc c = (acc.reverse ++ (xs ++ ys), c + 2 * (xs.length + ys.length) + 3) := by
  induction xs generalizing acc c with
  | nil =>
    rw [left, right_eq, List.nil_append, List.length_nil]
    congr 1
    omega
  | cons b bs ih =>
    rw [left, ih, List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append,
      List.length_cons]
    congr 1
    omega

theorem execution (xs ys acc : Bits) :
    execute QueueFields.code (2 * (xs.length + ys.length) + 3) ⟨0,xs,ys,acc⟩ =
      some (left xs ys acc 0) := by
  rw [QueueFields.execution, result, Nat.zero_add]

open Binary

/-- Move the clock to the opposite stack, then drain that stack. -/
def move : Bits → Bits → ℕ → Bits × ℕ
  | [], stack, c => right stack [] (c + 1)
  | b :: bs, stack, c => move bs (b :: stack) (c + 2)

theorem move_eq (xs stack : Bits) (c : ℕ) :
    move xs stack c = (xs.reverse ++ stack, c + 4 * xs.length + 2 * stack.length + 3) := by
  induction xs generalizing stack c with
  | nil =>
    simp only [move, right_eq, List.reverse_nil, List.nil_append, List.length_nil]
    congr 1
    omega
  | cons b bs ih =>
    rw [move, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.length_cons]
    congr 1
    omega

theorem reverse_execution (xs : Bits) :
    run BitRoutine.reverse.code xs (BitRoutine.reverse.fuel xs.length) =
      some (move xs [] 0) := by
  simpa [move_eq] using FrameReverse.execution xs

def prepare (ticks xs : Bits) : Bits × ℕ :=
  let r := move ticks [] 0
  left r.1 xs [] r.2

theorem prepare_eq : prepare = QueueWire.prepare := by
  funext ticks xs
  rw [prepare, QueueWire.prepared]
  simp only [move_eq, List.append_nil, result, List.reverse_nil, List.nil_append,
    List.length_reverse, QueueClockInput.wire, List.length_nil]
  congr 1
  omega

/-- The two loop phases have disjoint charges. Recover the two lengths
from their measured counts without traversing either input again. -/
def source (k : ℕ) (ticks xs : Bits) : Option (Bits × ℕ) := do
  let (rev, c) := move ticks [] 0
  let (input, d) := left rev xs [] 0
  let p := QueueWire.machine k ((c - 3) / 4)
  let (z, t) ← IndexedCode.evalCode p.code input (p.fuel ((d - 3) / 2))
  return (z, c + d + t)

theorem source_eq : source = CursorEntry.source := by
  funext k ticks xs
  rw [source, CursorEntry.source, ← prepare_eq, prepare]
  simp only [move_eq, result, List.length_nil, List.append_nil, List.reverse_nil,
    List.nil_append, List.length_reverse, IndexedCode.compute, List.length_append,
    Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  rw [show (4 * ticks.length + 3 - 3) / 4 = ticks.length by omega,
    show (2 * (ticks.length + xs.length) + 3 - 3) / 2 = ticks.length + xs.length by omega,
    ← Nat.add_assoc]

def enclose : Bits → Bits → ℕ → Bits × ℕ
  | [], acc, c => ((false :: acc).reverse, c + 3)
  | b :: bs, acc, c => enclose bs (b :: true :: acc) (c + 3)

theorem enclose_eq (xs acc : Bits) (c : ℕ) :
    enclose xs acc c = (acc.reverse ++ frame xs, c + 3 * xs.length + 3) := by
  induction xs generalizing acc c with
  | nil => simp [enclose, frame]
  | cons b bs ih =>
    simp only [enclose, ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, frame]
    congr 1
    omega

theorem frame_execution (xs acc : Bits) :
    execute QueueFields.frameCode (3 * xs.length + 3) ⟨0, xs, [], acc⟩ =
      some (enclose xs acc 0) := by
  rw [QueueFields.frame_run, enclose_eq, Nat.zero_add]

def assemble (xs ys : Bits) : Bits × ℕ :=
  let f := enclose xs [] 0
  left f.1 ys [] f.2

theorem assemble_eq : assemble = QueueOutput.assemble := by
  funext xs ys
  rw [assemble, QueueOutput.assembled]
  simp only [enclose_eq, result, List.reverse_nil, List.nil_append, SystemFrames.frame_length]
  congr 1
  omega

/-- Read the delimited prefix, then copy the untouched suffix.
A missing delimiter or truncated pair reaches the invalid program counter. -/
def read : Bits → Bits → ℕ → Option (Bits × ℕ)
  | false :: ys, acc, c => some (right ys acc (c + 1))
  | true :: b :: xs, acc, c => read xs (b :: acc) (c + 3)
  | _, _, _ => none

theorem read_eq (xs ys acc : Bits) (c : ℕ) :
    read (frame xs ++ ys) acc c =
      some (acc.reverse ++ (xs ++ ys), c + 3 * xs.length + 2 * ys.length + 3) := by
  induction xs generalizing acc c with
  | nil =>
    simp only [frame, List.cons_append, List.nil_append, read, right_eq, List.length_nil]
    congr 2
    omega
  | cons b bs ih =>
    simp only [frame, List.cons_append, read, ih, List.reverse_cons, List.append_assoc,
      List.length_cons]
    congr 2
    omega

theorem prefix_execution (xs ys : Bits) :
    run QueuePrepend.routine.code (frame xs ++ ys)
        (QueuePrepend.routine.fuel (frame xs ++ ys).length) =
      read (frame xs ++ ys) [] 0 := by
  rw [QueuePrepend.execution, read_eq, Nat.zero_add, List.reverse_nil, List.nil_append]

def push (xs ys : Bits) : Bits × ℕ :=
  let a := assemble xs ys
  (read a.1 [] a.2).get (by simp only [a, assemble_eq, QueueOutput.assembled, read_eq]; rfl)

theorem push_eq : push = QueueOutput.push := by
  funext xs ys
  simp only [push, assemble_eq, QueueOutput.assembled, read_eq, Option.get_some,
    QueueOutput.pushed, List.reverse_nil, List.nil_append]
  congr 1
  omega

def store {k : ℕ} (ts : BranchTape.Queue k) (suffix : Bits) : Bits × ℕ :=
  let (xs, t) := QueueOutput.emit ts
  let (ys, u) := push xs suffix
  (ys, t + u)

theorem store_eq {k : ℕ} : store (k := k) = QueueOutput.store := by
  funext ts suffix
  rw [store, push_eq, QueueOutput.store]

end FlatnessBits.WireJoin
