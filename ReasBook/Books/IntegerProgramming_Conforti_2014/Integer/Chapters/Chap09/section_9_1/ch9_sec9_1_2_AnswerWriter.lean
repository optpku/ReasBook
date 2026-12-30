/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AttachWord
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize

/-! Exercise 9.10. The final writer emits the tag and copies every bit
of the canonical witness. The host selects the tag and prepares the
witness tape. The count covers the writing machine only. -/
namespace FlatnessBits.AnswerWriter
open Polynomial

def write (tag : Bool) (xs : Bits) : Option (Bits × ℕ) :=
  let r := AttachWord.routine [tag]
  FlatnessBits.run r.code xs (r.fuel xs.length)

def run {n : ℕ} (z : Option (Fin n → ℤ)) : Option (Bits × ℕ) :=
  match z with
  | none => write true []
  | some x => write false (vector x)

theorem execution {n : ℕ} (z : Option (Fin n → ℤ)) :
    run z = some (z.elim [true] (fun x ↦ false :: vector x),
      4 * z.elim 0 EncodingSize.integerVector + 3) := by
  cases z with
  | none => exact AttachWord.exact_run [true] []
  | some x =>
    have h := AttachWord.exact_run [false] (vector x)
    rw [show [false].length + 2 * (vector x).length + 2 =
      1 + 2 * (2 * EncodingSize.integerVector x) + 2 by rw [RestoreSize.vector_bits]; rfl] at h
    rw [show 1 + 2 * (2 * EncodingSize.integerVector x) + 2 =
      4 * EncodingSize.integerVector x + 3 by omega] at h
    exact h

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (z : Option (Fin n → ℤ)),
    ∃ t, run z = some (z.elim [true] (fun x ↦ false :: vector x), t) ∧
      t ≤ p.eval (z.elim 0 EncodingSize.integerVector) := by
  refine ⟨4 * X + 3, ?_⟩
  intro n z
  exact ⟨_, execution z, by simp⟩

end FlatnessBits.AnswerWriter
