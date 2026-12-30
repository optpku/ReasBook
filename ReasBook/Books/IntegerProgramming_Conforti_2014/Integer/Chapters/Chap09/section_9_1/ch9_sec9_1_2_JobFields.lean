/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobStack

namespace FlatnessBits.JobFields
open Binary JobStack
open ProgramChain (Steps step stop)

def nested : Bits → Bits
  | [] => []
  | b :: xs => true :: true :: true :: b :: nested xs

theorem nested_frame (p a b : Bits) :
    frame (frame (p ++ a) ++ b) = nested p ++ frame (frame a ++ b) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change true :: true :: true :: x :: frame (frame (p ++ a) ++ b) = _
    rw [ih]
    rfl

/-- Emit two levels of escaping and retain the shared matrix for the next job. -/
theorem matrix (p t r w : Bits) :
    Steps code ⟨13,frame p ++ t,r,w⟩ ⟨22,t,p.reverse ++ r,(nested p).reverse ++ w⟩
      (7*p.length+1) := by
  induction p generalizing r w with
  | nil =>
    refine step (i := .pop false 37 22 14) rfl rfl ?_
    exact stop
  | cons x p ih =>
    simp only [nested,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ]
    refine step (i := .pop false 37 22 14) rfl rfl ?_
    refine step (i := .emit true 15) rfl rfl ?_
    refine step (i := .emit true 16) rfl rfl ?_
    refine step (i := .emit true 17) rfl rfl ?_
    refine step (i := .pop false 37 18 19) rfl rfl ?_
    cases x
    · refine step (i := .push true false 20) rfl rfl ?_
      refine step (i := .emit false 13) rfl rfl ?_
      exact ih _ _
    · refine step (i := .push true true 21) rfl rfl ?_
      refine step (i := .emit true 13) rfl rfl ?_
      exact ih _ _

theorem shift (a t r w : Bits) :
    Steps code ⟨22,frame a ++ t,r,w⟩ ⟨29,t,r,(nested a).reverse ++ w⟩
      (6*a.length+1) := by
  induction a generalizing w with
  | nil =>
    refine step (i := .pop false 37 29 23) rfl rfl ?_
    exact stop
  | cons x a ih =>
    simp only [nested,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ]
    refine step (i := .pop false 37 29 23) rfl rfl ?_
    refine step (i := .emit true 24) rfl rfl ?_
    refine step (i := .emit true 25) rfl rfl ?_
    refine step (i := .emit true 26) rfl rfl ?_
    refine step (i := .pop false 37 27 28) rfl rfl ?_
    cases x
    · refine step (i := .emit false 22) rfl rfl ?_
      exact ih _
    · refine step (i := .emit true 22) rfl rfl ?_
      exact ih _

theorem systemBits (b t r w : Bits) :
    Steps code ⟨31,frame b ++ t,r,w⟩ ⟨4,t,r,(frame b).reverse ++ w⟩
      (4*b.length+2) := by
  induction b generalizing w with
  | nil =>
    refine step (i := .pop false 37 36 32) rfl rfl ?_
    refine step (i := .emit false 4) rfl rfl ?_
    exact stop
  | cons x b ih =>
    simp only [frame,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.mul_succ]
    refine step (i := .pop false 37 36 32) rfl rfl ?_
    refine step (i := .emit true 33) rfl rfl ?_
    refine step (i := .pop false 37 34 35) rfl rfl ?_
    cases x
    · refine step (i := .emit false 31) rfl rfl ?_
      exact ih _
    · refine step (i := .emit true 31) rfl rfl ?_
      exact ih _

theorem close (b t r w : Bits) :
    Steps code ⟨29,frame b ++ t,r,w⟩
      ⟨4,t,r,(frame b).reverse ++ (false :: true :: w)⟩ (4*b.length+4) := by
  refine step (i := .emit true 30) rfl rfl ?_
  refine step (i := .emit false 31) rfl rfl ?_
  exact systemBits _ _ _ _

end FlatnessBits.JobFields
