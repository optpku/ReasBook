/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClockDigits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryFrame
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryScale

/-! Compile a fixed polynomial into a two-stack program.
Its only runtime input is the original bit string. The accounting
includes all transfers of the unary intermediate strings. -/
namespace FlatnessBits.UnaryClock
open Polynomial ClockDigits UnaryScale UnaryFrame

def stages : List ℕ → BitRoutine → BitRoutine
  | [], k => k
  | a :: cs, k => stages cs (routine.seq ((increase a).seq k))

def compile (cs : List ℕ) : BitRoutine := start.seq (stages cs finish)

theorem pipeline (cs : List ℕ) (n : ℕ) (k : BitRoutine) (out : Bits)
    (h : k.Emits (pair n (value cs n)) out) : (stages cs k).Emits (pair n 0) out := by
  induction cs generalizing k with
  | nil => exact h
  | cons a cs ih =>
    rw [stages]
    apply ih
    refine BitRoutine.chain (emits n (value cs n)) (BitRoutine.chain ?_ h)
    have he : pair n (value (a::cs) n) =
        pair n (n * value cs n) ++ List.replicate a true := by
      simp only [value, pair, List.replicate_add, List.append_assoc, List.cons_append]
    rw [he]
    exact add _ _

theorem generates (cs : List ℕ) (xs : Bits) :
    (compile cs).Emits xs (List.replicate (value cs xs.length) true) :=
  BitRoutine.chain (init xs) (pipeline cs xs.length finish _ (extract _ _))

theorem measured (cs : List ℕ) : ∃ q : Polynomial ℕ, ∀ xs : Bits,
    ∃ t, run (compile cs).code xs (q.eval xs.length) =
      some (List.replicate (value cs xs.length) true, t) ∧
      value cs xs.length < t ∧ t ≤ q.eval xs.length := by
  obtain ⟨q, hq⟩ := (compile cs).polynomial
  refine ⟨q, fun xs ↦ ?_⟩
  rw [hq]
  simpa only [List.length_replicate] using BitRoutine.measured (generates cs xs)

theorem polynomial (p : Polynomial ℕ) : ∃ (code : Program) (q : Polynomial ℕ), ∀ xs : Bits,
    ∃ t, run code xs (q.eval xs.length) =
      some (List.replicate (p.eval xs.length) true, t) ∧
      p.eval xs.length < t ∧ t ≤ q.eval xs.length := by
  obtain ⟨cs, he⟩ := represents p
  obtain ⟨q, hq⟩ := measured cs
  exact ⟨(compile cs).code, q, fun xs ↦ by rw [← he]; exact hq xs⟩

end FlatnessBits.UnaryClock
