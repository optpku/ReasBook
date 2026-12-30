/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualFrame
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutineRun

/-! A fixed program to prepend the new records to the saved queue
suffix. Its input contains a framed first word and a raw suffix. The
cost includes consuming the delimiter and copying both words. -/
namespace FlatnessBits.QueuePrepend
open Binary Polynomial ProgramChain

def code : Program :=
  [.pop false 8 4 1, .pop false 8 2 3, .emit false 0, .emit true 0,
   .pop false 7 5 6, .emit false 4, .emit true 4, .halt]

def routine : BitRoutine where
  code := code
  fuel := fun n ↦ 2*n+1
  polynomial := ⟨2*X+1,by intro n; simp⟩

private theorem copy (ys acc : Bits) :
    execute code (2*ys.length+2) ⟨4,ys,[],acc⟩ =
      some (acc.reverse ++ ys,2*ys.length+2) := by
  induction ys generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b ys ih =>
    have hs : Steps code ⟨4,b :: ys,[],acc⟩ ⟨4,ys,[],b :: acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(ys.length+1)+2 = 2*ys.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hs (ih _)

private theorem prefix_run (xs ys acc : Bits) :
    execute code (3*xs.length+2*ys.length+3) ⟨0,frame xs ++ ys,[],acc⟩ =
      some (acc.reverse ++ (xs ++ ys),3*xs.length+2*ys.length+3) := by
  induction xs generalizing acc with
  | nil =>
    have hs : Steps code ⟨0,false :: ys,[],acc⟩ ⟨4,ys,[],acc⟩ 1 := step rfl rfl stop
    simpa [frame] using hs (copy ys acc)
  | cons b xs ih =>
    have hs : Steps code ⟨0,true :: b :: (frame xs ++ ys),[],acc⟩
        ⟨0,frame xs ++ ys,[],b :: acc⟩ 3 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons,show 3*(xs.length+1)+2*ys.length+3 =
      3*xs.length+2*ys.length+3+3 by omega]
    simpa only [frame,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append] using hs (ih _)

theorem execution (xs ys : Bits) :
    run routine.code (frame xs ++ ys) (routine.fuel (frame xs ++ ys).length) =
      some (xs ++ ys,3*xs.length+2*ys.length+3) := by
  have he := stable (prefix_run xs ys []) xs.length
  have hf : routine.fuel (frame xs ++ ys).length =
      3*xs.length+2*ys.length+3+xs.length := by
    simp only [routine,List.length_append,SystemFrames.frame_length]
    omega
  rw [hf]
  exact he

def push (xs ys : Bits) := RoutineRun.run routine (frame xs ++ ys)
  ⟨xs ++ ys,_,execution xs ys⟩

theorem result (xs ys : Bits) :
    push xs ys = (xs ++ ys,3*xs.length+2*ys.length+3) :=
  RoutineRun.exact_run _ (execution xs ys)

end FlatnessBits.QueuePrepend
