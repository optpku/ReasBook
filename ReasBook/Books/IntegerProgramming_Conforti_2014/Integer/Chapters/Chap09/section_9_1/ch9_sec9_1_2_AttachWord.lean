/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Stream

/-! Write a fixed word and then copy every remaining input bit. -/
namespace FlatnessBits.AttachWord
open Stream Polynomial
open ProgramChain (Steps step stop)

def copy : Block := fun k ↦
  [.pop false (k+3) (k+1) (k+2), .emit false k, .emit true k, .halt]

private theorem copy_run (pre : Program) (xs acc : Bits) :
    execute (pre ++ copy pre.length) (2*xs.length+2) (state pre.length xs acc) =
      some (acc ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => simp [state,copy,execute,advance]
  | cons b xs ih =>
    specialize ih (acc ++ [b])
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+1+1 by omega]
    have h : Steps (pre ++ copy pre.length) (state pre.length (b::xs) acc)
        (state pre.length xs (acc ++ [b])) 2 := by
      simp only [state,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.cons_append,List.nil_append]
      refine step (i := .pop false (pre.length+3) (pre.length+1) (pre.length+2))
        (by simp [copy]) rfl ?_
      cases b
      · exact step (i := .emit false pre.length) (by simp [copy]) rfl stop
      · exact step (i := .emit true pre.length) (by simp [copy]) rfl stop
    simpa only [List.append_assoc,List.singleton_append] using h ih

def routine (w : Bits) : BitRoutine where
  code := write w 0 ++ copy (write w 0).length
  fuel := fun n ↦ w.length + 2*n + 2
  polynomial := ⟨C w.length + 2*X + 2, fun n ↦ by simp⟩

theorem exact_run (w xs : Bits) :
    run (routine w).code xs ((routine w).fuel xs.length) =
      some (w ++ xs,w.length + 2*xs.length + 2) := by
  have h := writes w [] (copy (write w 0).length) xs [] (w ++ xs) (2*xs.length+2)
    (2*xs.length+2) (by
      simpa only [List.length_nil,List.nil_append,Nat.zero_add] using copy_run (write w 0) xs w)
  simp only [routine]
  rw [show w.length + 2*xs.length + 2 = 2*xs.length + 2 + w.length by omega]
  exact h

theorem emits (w xs : Bits) : (routine w).Emits xs (w ++ xs) :=
  ⟨_,exact_run w xs⟩

end FlatnessBits.AttachWord
