/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! A unary index counts how many frames to skip. The next frame is
decoded and emitted, with the unread suffix left on the input stack. -/
namespace FlatnessBits.RecordAt
open Binary Polynomial
open ProgramChain (Steps step stop join)

def code : Program :=
  [.pop false 10 3 1, .pop false 10 10 2, .push true true 0,
   .pop true 6 10 4, .pop false 10 3 5, .pop false 10 4 4,
   .pop false 10 10 7, .pop false 10 8 9, .emit false 6, .emit true 6, .halt]

def routine : BitRoutine :=
  ⟨code,fun n ↦ 2*n,⟨2*X,fun n ↦ by simp⟩⟩

private theorem load (n : ℕ) (tail r : Bits) :
    Steps code ⟨0,frame (List.replicate n true) ++ tail,r,[]⟩
      ⟨3,tail,List.replicate n true ++ r,[]⟩ (3*n+1) := by
  induction n generalizing r with
  | zero => exact step (i := .pop false 10 3 1) rfl rfl stop
  | succ n ih =>
    rw [show 3*(n+1)+1 = 3*n+1+3 by omega]
    rw [List.replicate_succ]
    refine step (i := .pop false 10 3 1) rfl rfl ?_
    refine step (i := .pop false 10 10 2) rfl rfl ?_
    refine step (i := .push true true 0) rfl rfl ?_
    have he : true :: List.replicate n true ++ r = List.replicate n true ++ true :: r := by
      rw [← List.replicate_succ,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [he]
    exact ih _

private theorem skip (x tail r : Bits) :
    Steps code ⟨4,frame x ++ tail,r,[]⟩ ⟨3,tail,r,[]⟩ (frame x).length := by
  induction x with
  | nil => exact step (i := .pop false 10 3 5) rfl rfl stop
  | cons b x ih =>
    refine step (i := .pop false 10 3 5) rfl rfl ?_
    refine step (i := .pop false 10 4 4) rfl rfl ?_
    cases b <;> exact ih

private theorem seek (xs : List Bits) (tail : Bits) :
    Steps code ⟨3,xs.flatMap frame ++ tail,List.replicate xs.length true,[]⟩
      ⟨6,tail,[],[]⟩ (xs.length + (xs.flatMap frame).length + 1) := by
  induction xs with
  | nil => exact step (i := .pop true 6 10 4) rfl rfl stop
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.flatMap_cons,List.length_append,List.append_assoc]
    rw [show xs.length+1+((frame x).length+(xs.flatMap frame).length)+1 =
      (frame x).length+(xs.length+(xs.flatMap frame).length+1)+1 by omega]
    refine step (i := .pop true 6 10 4) rfl rfl ?_
    exact join (skip _ _ _) ih

private theorem read (x tail acc : Bits) :
    Steps code ⟨6,frame x ++ tail,[],acc⟩ ⟨10,tail,[],x.reverse ++ acc⟩ (3*x.length+1) := by
  induction x generalizing acc with
  | nil => exact step (i := .pop false 10 10 7) rfl rfl stop
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (i := .pop false 10 10 7) rfl rfl ?_
    refine step (i := .pop false 10 8 9) rfl rfl ?_
    cases b
    · exact step (i := .emit false 6) rfl rfl (ih _)
    · exact step (i := .emit true 6) rfl rfl (ih _)

def cost (xs : List Bits) (x : Bits) := 4*xs.length + (xs.flatMap frame).length + 3*x.length + 4

theorem execution (xs : List Bits) (tail x : Bits) :
    run code (frame (List.replicate xs.length true) ++
      (xs.flatMap frame ++ (frame x ++ tail))) (cost xs x) = some (x,cost xs x) := by
  have hl := load xs.length (xs.flatMap frame ++ (frame x ++ tail)) []
  rw [List.append_nil] at hl
  have hr := read x tail []
  rw [List.append_nil] at hr
  have hh : execute code 1 ⟨10,tail,[],x.reverse⟩ = some (x,1) := by
    simpa only [List.reverse_reverse] using
      (show execute code 1 ⟨10,tail,[],x.reverse⟩ = some (x.reverse.reverse,1) from rfl)
  rw [show cost xs x = 1+(3*x.length+1)+(xs.length+(xs.flatMap frame).length+1)+
    (3*xs.length+1) by unfold cost; omega]
  exact hl (seek xs _ (hr hh))

theorem emits (xs ys : List Bits) (x : Bits) :
    routine.Emits (frame (List.replicate xs.length true) ++ (xs ++ x :: ys).flatMap frame) x := by
  rw [List.flatMap_append,List.flatMap_cons]
  refine ⟨_,run_mono (execution xs _ x) ?_⟩
  simp only [routine,cost,List.length_append,SignedSum.frame_size,List.length_replicate]
  omega

end FlatnessBits.RecordAt
