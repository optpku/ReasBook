/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackTrace
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CounterBits

/-! Cost of recording one more instruction on a separate pair of stacks.
Only the initial run of ones and the next position need to be visited. -/
namespace FlatnessBits.StackTick
open ReadDigits (trace)
open CounterBits (value)

def code : Program :=
  [.pop false 1 1 2, .push false true 3, .push true false 0,
   .pop true 5 4 4, .push false false 3, .halt]

def incr : Bits → Bits
  | [] => [true]
  | false :: xs => true :: xs
  | true :: xs => false :: incr xs

def carries : Bits → ℕ
  | true :: xs => carries xs + 1
  | _ => 0

def potential : Bits → ℕ
  | [] => 0
  | false :: xs => potential xs
  | true :: xs => potential xs + 4

theorem value_incr (x : Bits) : value (incr x) = value x + 1 := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp only [incr, value, ih]; omega

theorem deposit (x : Bits) :
    4 * carries x + 4 + potential (incr x) = potential x + 8 := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp only [incr, potential, carries] <;> omega

private def inc (p : Option (Bits × Bits × ℕ)) := do
  let (a, b, t) ← p
  return (a, b, t + 1)

private theorem restore (j : ℕ) (x : Bits) :
    trace code (2*j+2) ⟨3, x, List.replicate j false, []⟩ =
      some ([], List.replicate j false ++ x, 2*j+2) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have h : trace code (2*j+2+2) ⟨3,x,false :: List.replicate j false,[]⟩ =
        inc (inc (trace code (2*j+2) ⟨3,false :: x,List.replicate j false,[]⟩)) := rfl
    rw [show 2 * (j+1)+2 = 2*j+2+2 by omega, List.replicate_succ, h, ih,
      ← show [false] ++ x = false :: x from rfl, ← List.append_assoc,
      ← List.replicate_succ']
    rw [List.replicate_succ]
    rfl

theorem trace_incr (x : Bits) (j : ℕ) :
    trace code (4 * carries x + 2*j + 4) ⟨0,x,List.replicate j false,[]⟩ =
      some ([], List.replicate j false ++ incr x, 4 * carries x + 2*j + 4) := by
  have base (j : ℕ) (a b : Bits) (h : trace code (2*j+2+2) ⟨0,a,List.replicate j false,[]⟩ =
      inc (inc (trace code (2*j+2) ⟨3,b,List.replicate j false,[]⟩))) :
      trace code (2*j+4) ⟨0,a,List.replicate j false,[]⟩ =
        some ([], List.replicate j false ++ b, 2*j+4) := by
    rw [show 2*j+4 = 2*j+2+2 by omega, h, restore]
    rfl
  induction x generalizing j with
  | nil => simpa only [carries, Nat.mul_zero, Nat.zero_add, incr] using base j [] [true] rfl
  | cons b xs ih =>
    cases b with
    | false =>
      simpa only [carries, Nat.mul_zero, Nat.zero_add, incr] using base j (false :: xs) (true :: xs) rfl
    | true =>
      let k := 4 * carries xs + 2*(j+1) + 4
      have h : trace code (k+2) ⟨0,true :: xs,List.replicate j false,[]⟩ =
          inc (inc (trace code k ⟨0,xs,List.replicate (j+1) false,[]⟩)) := rfl
      rw [carries, show 4 * (carries xs + 1) + 2*j + 4 = k+2 by unfold k; omega, h]
      unfold k
      rw [ih, List.replicate_succ', List.append_assoc, List.singleton_append, incr]
      rfl

def tick (x : Bits) : Bits × ℕ :=
  (StackTrace.walk code {left := x} (StackTrace.terminates (trace_incr x 0)) 0).2

theorem exact_tick (x : Bits) : tick x = (incr x, 4 * carries x + 4) := by
  have h := trace_incr x 0
  rw [List.replicate_zero] at h
  rw [tick, StackTrace.simulate _ h]
  simp

end FlatnessBits.StackTick
