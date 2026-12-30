/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryClock
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TokenRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TotalRun

/-! The clock producer runs to halt. Its output is consumed, one mark
per instruction, by the bounded evaluator. No call to polynomial
evaluation or to the length of the input occurs in either definition. -/
namespace FlatnessBits.ClockCall
open Polynomial

theorem terminates (cs : List ℕ) (xs : Bits) :
    TotalRun.Halts (UnaryClock.compile cs).code xs := by
  obtain ⟨t, ht⟩ := UnaryClock.generates cs xs
  exact ⟨_, _, t, ht⟩

def prepare (cs : List ℕ) (xs : Bits) : Bits × ℕ :=
  TotalRun.run (UnaryClock.compile cs).code xs (terminates cs xs)

def call (cs : List ℕ) (code : Program) (xs : Bits) : Option (Bits × ℕ) := do
  let (ticks, v) := prepare cs xs
  let (ys, w) ← TokenRun.run code xs ticks
  return (ys, v + w)

theorem cost (cs : List ℕ) : ∃ q : Polynomial ℕ, ∀ xs : Bits,
    (prepare cs xs).1 = List.replicate (ClockDigits.value cs xs.length) true ∧
    ClockDigits.value cs xs.length < (prepare cs xs).2 ∧
    (prepare cs xs).2 ≤ q.eval xs.length := by
  obtain ⟨q, hq⟩ := UnaryClock.measured cs
  refine ⟨q, fun xs ↦ ?_⟩
  obtain ⟨t, ht, hl, hb⟩ := hq xs
  rw [prepare, TotalRun.agrees _ ht]
  exact ⟨rfl, hl, hb⟩

theorem exact_call (cs : List ℕ) (code : Program) (xs : Bits) :
    call cs code xs =
      (run code xs (ClockDigits.value cs xs.length)).map
        (fun z ↦ (z.1, (prepare cs xs).2 + 2 * z.2)) := by
  obtain ⟨_, hp⟩ := cost cs
  have h := (hp xs).1
  unfold call
  cases he : prepare cs xs with
  | mk ticks v =>
    rw [he] at h
    change ticks = _ at h
    simp only [TokenRun.agrees, h, List.length_replicate]
    cases run code xs (ClockDigits.value cs xs.length) <;> rfl

theorem compile_solver (s : Solver) : ∃ (cs : List ℕ) (p : Polynomial ℕ),
    ∀ xs ys, s.Produces xs ys → ∃ t,
    call cs s.code xs = some (ys, t) ∧ ys.length < t ∧ t ≤ p.eval xs.length := by
  obtain ⟨cs, he⟩ := ClockDigits.represents s.bound
  obtain ⟨q, hq⟩ := cost cs
  refine ⟨cs, q + 2 * s.bound, ?_⟩
  intro xs ys h
  obtain ⟨t, ht, hl, hb⟩ := Solver.measured h
  refine ⟨(prepare cs xs).2 + 2 * t, ?_, by omega, ?_⟩
  · rw [exact_call, he, ht]
    rfl
  · rw [eval_add, eval_mul, eval_ofNat]
    exact Nat.add_le_add (hq xs).2.2 (Nat.mul_le_mul_left _ hb)

end FlatnessBits.ClockCall
