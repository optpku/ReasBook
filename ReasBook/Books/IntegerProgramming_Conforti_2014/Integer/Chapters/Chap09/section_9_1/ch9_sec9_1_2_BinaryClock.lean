/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryClock
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryRows

/-! Unary polynomial evaluation with binary constants in the finite
program. The large coefficients in the witness bound must not require
one instruction per unit merely to construct the code. -/
namespace FlatnessBits.BinaryClock
open Polynomial Binary ClockDigits
open BitRoutine (chain first rev)

def readMarks : BitRoutine :=
  ⟨[.pop false 2 2 1, .emit true 0, .halt], fun l ↦ 2 * l,
    ⟨2 * X, fun _ ↦ by simp⟩⟩

private theorem strip (k : ℕ) (acc : Bits) :
    execute readMarks.code (2 * k + 2) ⟨0, List.replicate k true ++ [false], [], acc⟩ =
      some (acc.reverse ++ List.replicate k true, 2 * k + 2) := by
  induction k generalizing acc with
  | zero => rw [List.replicate_zero, List.append_nil]; rfl
  | succ k ih =>
    have hs : ProgramChain.Steps readMarks.code
        ⟨0, true :: (List.replicate k true ++ [false]), [], acc⟩
        ⟨0, List.replicate k true ++ [false], [], true :: acc⟩ 2 :=
      ProgramChain.step (i := .pop false 2 2 1) rfl rfl
        (ProgramChain.step (i := .emit true 0) rfl rfl ProgramChain.stop)
    rw [List.replicate_succ, show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by omega]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append]
      using hs (ih _)

def unary (a : ℕ) : BitRoutine :=
  ⟨UnaryRows.code, fun _ ↦ 15 * a + 5, ⟨C (15 * a + 5), fun _ ↦ eval_C⟩⟩

def expand (a : ℕ) := (unary a).seq readMarks

theorem expand_spec (a : ℕ) : (expand a).Emits a.bits (List.replicate a true) := by
  obtain ⟨t, ht, hb⟩ := UnaryRows.linear a
  have hu : (unary a).Emits a.bits (List.replicate a true ++ [false]) :=
    ⟨t, run_mono ht hb⟩
  refine chain hu ⟨2 * a + 2, ?_⟩
  have he : readMarks.fuel (List.replicate a true ++ [false]).length = 2 * a + 2 := by
    simp [readMarks, Nat.mul_add]
  rw [he]
  exact strip a []

def add (a : ℕ) :=
  BitRoutine.reverse.seq ((AttachWord.routine (frame a.bits)).seq
    ((BitRoutine.head false (expand a)).seq BitRoutine.reverse))

theorem append (a : ℕ) (xs : Bits) : (add a).Emits xs (xs ++ List.replicate a true) := by
  have he := chain (rev xs) (chain (AttachWord.emits (frame a.bits) xs.reverse)
    (chain (first false xs.reverse (expand_spec a)) (rev _)))
  simpa only [FrameMachine.output, Bool.false_eq_true, if_false, List.reverse_append,
    List.reverse_reverse, List.reverse_replicate] using he

def stages : List ℕ → BitRoutine → BitRoutine
  | [], k => k
  | a :: cs, k => stages cs (UnaryScale.routine.seq ((add a).seq k))

theorem pipeline (cs : List ℕ) (n : ℕ) (k : BitRoutine) (out : Bits)
    (h : k.Emits (UnaryScale.pair n (value cs n)) out) :
    (stages cs k).Emits (UnaryScale.pair n 0) out := by
  induction cs generalizing k with
  | nil => exact h
  | cons a cs ih =>
    apply ih
    refine chain (UnaryScale.emits n (value cs n)) (chain ?_ h)
    have he : UnaryScale.pair n (value (a :: cs) n) =
        UnaryScale.pair n (n * value cs n) ++ List.replicate a true := by
      simp only [value, UnaryScale.pair, List.replicate_add, List.append_assoc, List.cons_append]
    rw [he]
    exact append _ _

def compile (cs : List ℕ) := UnaryFrame.start.seq (stages cs UnaryFrame.finish)

theorem generates (cs : List ℕ) (xs : Bits) :
    (compile cs).Emits xs (List.replicate (value cs xs.length) true) :=
  chain (UnaryFrame.init xs) (pipeline cs xs.length UnaryFrame.finish _ (UnaryFrame.extract _ _))

end FlatnessBits.BinaryClock
