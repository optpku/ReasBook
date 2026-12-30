/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AttachWord

/-! Two-stack input and output for a unary Horner evaluator.
The left field is the length of the original input, the right field
is the accumulator. A single zero separates the two strings of marks. -/
namespace FlatnessBits.UnaryFrame
open ProgramChain (step Steps stop)
open Polynomial

def start : BitRoutine :=
  ⟨[.pop false 2 1 1, .emit true 0, .emit false 3, .halt], fun n ↦ 2*n+3,
    ⟨2*X+3, by simp⟩⟩

private theorem scan (xs acc : Bits) :
    execute start.code (2*xs.length+3) ⟨0, xs, [], acc⟩ =
      some (acc.reverse ++ (List.replicate xs.length true ++ [false]), 2*xs.length+3) := by
  induction xs generalizing acc with
  | nil => simp [start, execute, advance]
  | cons b xs ih =>
    have h : Steps start.code ⟨0, b::xs, [], acc⟩ ⟨0, xs, [], true::acc⟩ 2 := by
      refine step (i := .pop false 2 1 1) rfl (u := ⟨1, xs, [], acc⟩) (by cases b <;> rfl) ?_
      exact step (i := .emit true 0) rfl rfl stop
    rw [List.length_cons, show 2*(xs.length+1)+3 = 2*xs.length+3+2 by omega]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.replicate_succ, List.cons_append] using h (ih (true::acc))

theorem init (xs : Bits) : start.Emits xs (List.replicate xs.length true ++ [false]) :=
  ⟨_, scan xs []⟩

def increase (a : ℕ) : BitRoutine :=
  BitRoutine.reverse.seq ((AttachWord.routine (List.replicate a true)).seq BitRoutine.reverse)

theorem add (xs : Bits) (a : ℕ) : (increase a).Emits xs (xs ++ List.replicate a true) := by
  have h := BitRoutine.chain (BitRoutine.rev xs) (BitRoutine.chain
    (AttachWord.emits (List.replicate a true) xs.reverse)
    (BitRoutine.rev (List.replicate a true ++ xs.reverse)))
  simpa only [List.reverse_append, List.reverse_reverse, List.reverse_replicate] using h

def finish : BitRoutine :=
  ⟨[.pop false 3 1 0, .pop false 3 2 2, .emit true 1, .halt],
    fun n ↦ 2*n+2, ⟨2*X+2, by simp⟩⟩

private theorem skip (n : ℕ) (tail : Bits) :
    Steps finish.code ⟨0, List.replicate n true ++ false::tail, [], []⟩
      ⟨1, tail, [], []⟩ (n+1) := by
  induction n with
  | zero => exact step (i := .pop false 3 1 0) rfl rfl stop
  | succ n ih => exact step (i := .pop false 3 1 0) rfl rfl ih

private theorem copy (a : ℕ) (acc : Bits) :
    execute finish.code (2*a+2) ⟨1, List.replicate a true, [], acc⟩ =
      some (acc.reverse ++ List.replicate a true, 2*a+2) := by
  induction a generalizing acc with
  | zero => simp [finish, execute, advance]
  | succ a ih =>
    have h : Steps finish.code ⟨1, List.replicate (a+1) true, [], acc⟩
        ⟨1, List.replicate a true, [], true::acc⟩ 2 := by
      refine step (i := .pop false 3 2 2) rfl rfl ?_
      exact step (i := .emit true 1) rfl rfl stop
    rw [show 2*(a+1)+2 = 2*a+2+2 by omega]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.replicate_succ] using h (ih (true::acc))

theorem extract (n a : ℕ) : finish.Emits
    (List.replicate n true ++ false::List.replicate a true) (List.replicate a true) := by
  refine ⟨_, run_mono (skip n _ (copy a [])) ?_⟩
  simp only [finish, List.length_append, List.length_cons, List.length_replicate]
  omega

end FlatnessBits.UnaryFrame
