/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

/-! Interpret a program with a separate unary instruction budget. Every
executed instruction, including halt, consumes one symbol. Charge one
read and one machine instruction. The producer of the tape is external. -/
namespace FlatnessBits.TokenRun

def consume (code : Program) : Bits → Config → Option (Bits × ℕ)
  | [], _ => none
  | _ :: rest, s => do
    let i ← code[s.pc]?
    match advance s i with
    | none => some (s.written.reverse, 2)
    | some next =>
      let result ← consume code rest next
      return (result.1, result.2 + 2)

def run (code : Program) (xs ticks : Bits) : Option (Bits × ℕ) :=
  consume code ticks {left := xs}

theorem simulation (code : Program) (ticks : Bits) (s : Config) :
    consume code ticks s =
      (execute code ticks.length s).map (fun z ↦ (z.1, 2 * z.2)) := by
  induction ticks generalizing s with
  | nil => rfl
  | cons b rest ih =>
    cases hi : code[s.pc]? with
    | none => simp [consume, execute, hi]
    | some i =>
      cases ha : advance s i with
      | none => simp [consume, execute, hi, ha]
      | some next =>
        cases hr : execute code rest.length next <;>
          simp [consume, execute, hi, ha, ih next, hr, Nat.mul_add]

theorem agrees (code : Program) (xs ticks : Bits) :
    run code xs ticks =
      (FlatnessBits.run code xs ticks.length).map (fun z ↦ (z.1, 2 * z.2)) :=
  simulation code ticks {left := xs}

end FlatnessBits.TokenRun
