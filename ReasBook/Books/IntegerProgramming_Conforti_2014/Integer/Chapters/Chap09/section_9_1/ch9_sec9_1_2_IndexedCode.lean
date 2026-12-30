/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Evaluate the same instruction trace using indexed code and a
tail-recursive counter. Even failing and out-of-fuel runs agree. -/
namespace FlatnessBits.IndexedCode

def loop (p : Array Instr) : ℕ → Config → ℕ → Option (Bits × ℕ)
  | 0,_,_ => none
  | fuel+1,s,t =>
    match p[s.pc]? with
    | none => none
    | some i =>
      match advance s i with
      | none => some (s.written.reverse,t+1)
      | some u => loop p fuel u (t+1)

theorem simulation (p : Program) (fuel : ℕ) (s : Config) (t : ℕ) :
    loop p.toArray fuel s t =
      (execute p fuel s).map (fun (xs,k) ↦ (xs,t+k)) := by
  induction fuel generalizing s t with
  | zero => rfl
  | succ fuel ih =>
    rw [loop,execute,List.getElem?_toArray]
    cases h : p[s.pc]? with
    | none => rfl
    | some i =>
      cases e : advance s i with
      | none => simp [e]
      | some u =>
        simp only [e,Option.bind_eq_bind,Option.bind_some,ih]
        cases execute p fuel u with
        | none => rfl
        | some z =>
          obtain ⟨ys,k⟩ := z
          simp [Nat.add_assoc,Nat.add_comm 1]

def evalCode (p : Program) (xs : Bits) (fuel : ℕ) :=
  loop p.toArray fuel {left := xs} 0

theorem exact_run (p : Program) (xs : Bits) (fuel : ℕ) :
    evalCode p xs fuel = run p xs fuel := by
  rw [evalCode,simulation]
  simp [run]

def compute (r : BitRoutine) (xs : Bits) := evalCode r.code xs (r.fuel xs.length)

theorem measured {r : BitRoutine} {xs ys : Bits} (h : r.Emits xs ys) :
    ∃ t, compute r xs = some (ys,t) ∧ ys.length < t ∧ t ≤ r.fuel xs.length := by
  rw [compute,exact_run]
  exact BitRoutine.measured h

end FlatnessBits.IndexedCode
