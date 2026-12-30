/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TotalRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadDigits

/-! Follow the machine until halt, keeping the returned left stack.
The termination proof and its rank are erased. The counter has no
influence on the choice of instruction or the stopping condition. -/
namespace FlatnessBits.StackTrace
open TotalRun
variable {p : Program} {s u : Config} {i : Instr}

theorem valid (h : Terminates p s) (he : p[s.pc]? = none) : False := by
  obtain ⟨_ | f, hf⟩ := h
  · contradiction
  · simp [execute, he] at hf

theorem next (h : Terminates p s) (hi : p[s.pc]? = some i)
    (ha : advance s i = some u) : Terminates p u := by
  obtain ⟨_ | f, hf⟩ := h
  · contradiction
  · refine ⟨f, ?_⟩
    cases he : execute p f u <;> simp_all [execute]

def walk (p : Program) (s : Config) (h : Terminates p s) (acc : ℕ) : Bits × Bits × ℕ :=
  match hi : p[s.pc]? with
  | none => (valid h hi).elim
  | some i =>
    match ha : advance s i with
    | none => (s.written.reverse, s.left, acc + 1)
    | some u => walk p u (next h hi ha) (acc + 1)
termination_by rank h
decreasing_by exact decrease h hi ha _

theorem simulate {f t : ℕ} {y z : Bits} (h : Terminates p s)
    (he : ReadDigits.trace p f s = some (y, z, t)) (acc : ℕ) :
    walk p s h acc = (y, z, acc + t) := by
  induction f generalizing s t acc with
  | zero => contradiction
  | succ f ih =>
    rw [walk]
    split
    · rename_i bad
      exact (valid h bad).elim
    · rename_i inst hi
      split
      · rename_i ha
        simp only [ReadDigits.trace, hi, Option.bind_eq_bind, Option.bind_some,
          ha, Option.some.injEq, Prod.mk.injEq] at he
        rw [← he.1, ← he.2.1, ← he.2.2]
      · rename_i u ha
        cases hd : ReadDigits.trace p f u with
        | none => simp [ReadDigits.trace, hi, ha, hd] at he
        | some b =>
          obtain ⟨out, left, cost⟩ := b
          simp only [ReadDigits.trace, hi, Option.bind_eq_bind, Option.bind_some, ha, hd,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          rw [ih (next h hi ha) hd, Nat.add_assoc, Nat.add_comm 1]

theorem terminates {f t : ℕ} {y z : Bits}
    (he : ReadDigits.trace p f s = some (y, z, t)) : Terminates p s := by
  refine ⟨f, ?_⟩
  rw [← ReadDigits.projection, he]
  rfl

end FlatnessBits.StackTrace
