/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TotalRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AnswerWriter

/-! Execute a halting routine without evaluating its budget. A proof
of a successful run is erased. Both output and cost come from follow. -/
namespace FlatnessBits.RoutineRun
open Polynomial

def run (r : BitRoutine) (xs : Bits) (h : ∃ ys, r.Emits xs ys) : Bits × ℕ :=
  TotalRun.run r.code xs (by
    obtain ⟨ys, t, ht⟩ := h
    exact ⟨_, ys, t, ht⟩)

theorem exact_run {r : BitRoutine} {xs ys : Bits} {t : ℕ} (h : ∃ y, r.Emits xs y)
    (ht : FlatnessBits.run r.code xs (r.fuel xs.length) = some (ys, t)) :
    run r xs h = (ys, t) :=
  TotalRun.agrees _ ht

theorem measured (r : BitRoutine) : ∃ p : Polynomial ℕ, ∀ (xs ys : Bits)
    (h : ∃ y, r.Emits xs y), r.Emits xs ys →
    (run r xs h).1 = ys ∧ (run r xs h).2 ≤ p.eval xs.length := by
  obtain ⟨p, hp⟩ := r.polynomial
  refine ⟨p, ?_⟩
  intro xs ys h he
  obtain ⟨t, ht, _, hb⟩ := BitRoutine.measured he
  rw [exact_run h ht, hp]
  exact ⟨rfl, hb⟩

def attach (w xs : Bits) : Bits × ℕ :=
  run (AttachWord.routine w) xs ⟨_, AttachWord.emits w xs⟩

theorem attached (w xs : Bits) :
    attach w xs = (w ++ xs, w.length + 2*xs.length + 2) :=
  exact_run _ (AttachWord.exact_run w xs)

def answer {n : ℕ} (a : Option (Fin n → ℤ)) : Bits × ℕ :=
  a.elim (attach [true] []) (fun z ↦ attach [false] (vector z))

theorem written {n : ℕ} (a : Option (Fin n → ℤ)) :
    answer a = (a.elim [true] (fun z ↦ false :: vector z),
      4 * a.elim 0 EncodingSize.integerVector + 3) := by
  have h : AnswerWriter.run a = some (answer a) := by
    cases a <;> simp only [AnswerWriter.run, AnswerWriter.write, answer, Option.elim,
      attached, AttachWord.exact_run]
  exact Option.some.inj (h.symm.trans (AnswerWriter.execution a))

end FlatnessBits.RoutineRun
