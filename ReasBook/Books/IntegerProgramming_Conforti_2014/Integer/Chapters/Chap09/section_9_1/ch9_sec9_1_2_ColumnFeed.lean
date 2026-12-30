/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnSum

/-! Expose both remaining stacks at halt, retaining precisely the
observable output and instruction count of the ordinary interpreter. -/
namespace FlatnessBits.ColumnFeed
open ColumnSum Binary

def trace (p : Program) : ℕ → Config → Option (Config × ℕ)
  | 0, _ => none
  | n+1, s => do
    let i ← p[s.pc]?
    match advance s i with
    | none => some (s,1)
    | some t =>
      let (r,c) ← trace p n t
      return (r,c+1)

theorem projection (p : Program) (n : ℕ) (s : Config) :
    (trace p n s).map (fun r ↦ (r.1.written.reverse,r.2)) = execute p n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases hi : p[s.pc]? with
    | none => simp [trace,execute,hi]
    | some i =>
      cases ha : advance s i with
      | none => simp [trace,execute,hi,ha]
      | some t => cases ht : trace p n t <;> simp [trace,execute,hi,ha,← ih t,ht]

/-- Halt at 3 for an empty multiplier, at 4 for a prepared operand.
The caller keeps the original right stack for the next call. -/
def reader : Program := [.pop false 3 1 2,.push true false 4,.push true true 4,.halt,.halt]

def read (xs ys : Bits) := (trace reader 3 ⟨0,xs,ys,[]⟩).get (by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl)

theorem empty (ys : Bits) : read [] ys = (⟨3,[],ys,[]⟩,2) := rfl

theorem more (a : Bool) (xs ys : Bits) :
    read (a::xs) ys = (⟨4,xs,a::ys,[]⟩,3) := by cases a <;> rfl

theorem progress {xs ys : Bits} (h : (read xs ys).1.pc = 4) :
    (read xs ys).1.left.length < xs.length := by
  cases xs with
  | nil => simp [empty] at h
  | cons b xs => rw [more];exact Nat.lt_succ_self _

theorem ready (u : Bits) {xs ys : Bits} (h : (read xs ys).1.pc = 4) :
    TotalRun.Terminates code ⟨0,u,(read xs ys).1.right,[]⟩ := by
  cases xs with
  | nil => simp [empty] at h
  | cons b xs =>
    rw [more]
    exact terminates (enters b u ys) (halts _ _ _ _ _)

def multiply (xs ys : Bits) : Bits × ℕ :=
  let r := read xs ys
  if h : r.1.pc = 4 then
    let a := multiply r.1.left ys
    let b := TotalRun.follow code ⟨0,a.1,r.1.right,[]⟩ (ready a.1 h)
    (b.1,r.2+a.2+b.2)
  else
    let z := clear r.1.right
    (z.1,r.2+z.2)
termination_by xs.length
decreasing_by exact progress h

theorem initial (ys : Bits) :
    multiply [] ys = ((clear ys).1,2+(clear ys).2) := by rw [multiply];rfl

theorem next_digit (g : Bool) (xs ys : Bits) :
    multiply (g::xs) ys =
      let a := multiply xs ys
      let b := shiftAdd a.1 g ys
      (b.1,3+a.2+b.2) := by
  rw [multiply]
  cases g <;> rfl

end FlatnessBits.ColumnFeed
