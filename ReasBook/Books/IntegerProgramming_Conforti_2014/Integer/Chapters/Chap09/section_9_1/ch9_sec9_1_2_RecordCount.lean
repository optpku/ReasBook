/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Count terminated variable-length records directly on the input stack. -/
namespace FlatnessBits.RecordCount
open Binary Polynomial
open ProgramChain (Steps step stop)

def code : Program :=
  [.pop false 3 2 1,.pop false 3 0 0,.emit true 0,.halt]

private theorem field (x tail acc : Bits) :
    Steps code ⟨0,frame x ++ tail,[],acc⟩ ⟨0,tail,[],true::acc⟩ ((frame x).length+1) := by
  induction x with
  | nil =>
    refine step (i := .pop false 3 2 1) rfl rfl ?_
    exact step (i := .emit true 0) rfl rfl stop
  | cons b x ih =>
    refine step (i := .pop false 3 2 1) rfl rfl ?_
    refine step (i := .pop false 3 0 0) rfl rfl ?_
    cases b <;> exact ih

def cost (xs : List Bits) := (xs.flatMap frame).length + xs.length + 2

private theorem scan (xs : List Bits) (acc : Bits) :
    execute code (cost xs) ⟨0,xs.flatMap frame,[],acc⟩ =
      some (acc.reverse ++ List.replicate xs.length true,cost xs) := by
  induction xs generalizing acc with
  | nil => rw [List.length_nil,List.replicate_zero,List.append_nil]; rfl
  | cons x xs ih =>
    have he : cost (x::xs) = cost xs + ((frame x).length+1) := by simp [cost]; omega
    rw [he,List.flatMap_cons]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      List.replicate_succ] using field x (xs.flatMap frame) acc (ih (true::acc))

theorem execution (xs : List Bits) :
    run code (xs.flatMap frame) (cost xs) = some (List.replicate xs.length true,cost xs) :=
  scan xs []

def routine : BitRoutine := ⟨code,fun n ↦ 2*n+2,⟨2*X+2,fun n ↦ by simp⟩⟩

theorem emits (xs : List Bits) :
    routine.Emits (xs.flatMap frame) (List.replicate xs.length true) := by
  refine ⟨_,run_mono (execution xs) ?_⟩
  change cost xs ≤ 2*(xs.flatMap frame).length+2
  have h : xs.length ≤ (xs.flatMap frame).length := FrameMachine.fields_le id xs
  unfold cost
  omega

end FlatnessBits.RecordCount
