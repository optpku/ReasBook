/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelAnswer

namespace FlatnessBits.JobStack
open Binary
open ProgramChain (Steps step stop join)

/-- The first frame is shared across the following pairs. The right stack
holds the reversed payload between pairs. Pointer 37 is outside the program. -/
def code : Program :=
  [.pop false 37 4 1, .pop false 37 2 3, .push true false 0,
   .push true true 0, .pop false 7 5 6, .push false false 8,
   .push false true 8, .halt, .push false false 9,
   .pop true 13 10 11, .push false false 12, .push false true 12,
   .push false true 9, .pop false 37 22 14, .emit true 15,
   .emit true 16, .emit true 17, .pop false 37 18 19,
   .push true false 20, .push true true 21, .emit false 13,
   .emit true 13, .pop false 37 29 23, .emit true 24,
   .emit true 25, .emit true 26, .pop false 37 27 28,
   .emit false 22, .emit true 22, .emit true 30,
   .emit false 31, .pop false 37 36 32, .emit true 33,
   .pop false 37 34 35, .emit false 31, .emit true 31,
   .emit false 4]

theorem load (p t r w : Bits) :
    Steps code ⟨0,frame p ++ t,r,w⟩ ⟨4,t,p.reverse ++ r,w⟩ (3*p.length+1) := by
  induction p generalizing r with
  | nil =>
    refine step (i := .pop false 37 4 1) rfl rfl ?_
    exact stop
  | cons b p ih =>
    rw [List.length_cons,Nat.mul_succ,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (i := .pop false 37 4 1) rfl rfl ?_
    refine step (i := .pop false 37 2 3) rfl rfl ?_
    cases b
    · refine step (i := .push true false 0) rfl rfl ?_
      exact ih _
    · refine step (i := .push true true 0) rfl rfl ?_
      exact ih _

theorem restore (r p t w : Bits) :
    Steps code ⟨9,frame p ++ t,r,w⟩ ⟨13,frame (r.reverse ++ p) ++ t,[],w⟩
      (3*r.length+1) := by
  induction r generalizing p with
  | nil =>
    refine step (i := .pop true 13 10 11) rfl rfl ?_
    exact stop
  | cons b r ih =>
    rw [List.length_cons,Nat.mul_succ,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (i := .pop true 13 10 11) rfl rfl ?_
    cases b
    · refine step (i := .push false false 12) rfl rfl ?_
      refine step (i := .push false true 9) rfl rfl ?_
      exact ih (false :: p)
    · refine step (i := .push false true 12) rfl rfl ?_
      refine step (i := .push false true 9) rfl rfl ?_
      exact ih (true :: p)

theorem start (p t w : Bits) (b : Bool) :
    Steps code ⟨4,b :: t,p.reverse,w⟩ ⟨13,frame p ++ b :: t,[],w⟩
      (3*p.length+4) := by
  have h := restore p.reverse [] (b :: t) w
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  refine step (i := .pop false 7 5 6) rfl rfl ?_
  cases b
  · refine step (i := .push false false 8) rfl rfl ?_
    refine step (i := .push false false 9) rfl rfl ?_
    exact h
  · refine step (i := .push false true 8) rfl rfl ?_
    refine step (i := .push false false 9) rfl rfl ?_
    exact h

end FlatnessBits.JobStack
