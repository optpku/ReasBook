/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerWireCover

namespace FlatnessBits.LevelFilter

open Binary Polynomial
open ProgramChain (Steps step stop)

/-- Each mark precedes one signed integer. A zero mark consumes the field
without emitting it. A one mark preserves every bit including its sign.
Only the start position may see the end of the input. -/
def code : Program :=
  [.pop false 11 1 4, .pop false 12 2 2, .pop false 12 0 3, .pop false 12 2 2,
   .pop false 12 5 6, .emit false 7, .emit true 7,
   .pop false 12 8 9, .emit false 0, .emit true 10, .pop false 12 5 6, .halt]

theorem omitBody (x tail acc : Bits) :
    Steps code ⟨2,frame x ++ tail,[],acc⟩ ⟨0,tail,[],acc⟩ (frame x).length := by
  induction x with
  | nil => exact step (i := .pop false 12 0 3) rfl rfl stop
  | cons b x ih =>
    refine step (i := .pop false 12 0 3) rfl rfl ?_
    refine step (i := .pop false 12 2 2) rfl rfl ?_
    cases b <;> exact ih

theorem copyBody (x tail acc : Bits) :
    Steps code ⟨7,frame x ++ tail,[],acc⟩
      ⟨0,tail,[],(frame x).reverse ++ acc⟩ (2 * (frame x).length) := by
  induction x generalizing acc with
  | nil =>
    refine step (i := .pop false 12 8 9) rfl rfl ?_
    exact step (i := .emit false 0) rfl rfl stop
  | cons b x ih =>
    simp only [frame,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*((frame x).length+1+1) = 2*(frame x).length+4 by omega]
    refine step (i := .pop false 12 8 9) rfl rfl ?_
    refine step (i := .emit true 10) rfl rfl ?_
    refine step (i := .pop false 12 5 6) rfl rfl ?_
    cases b
    · exact step (i := .emit false 7) rfl rfl (ih _)
    · exact step (i := .emit true 7) rfl rfl (ih _)

theorem omitted (j : ℤ) (tail acc : Bits) :
    Steps code ⟨0,false :: (integer j ++ tail),[],acc⟩
      ⟨0,tail,[],acc⟩ ((integer j).length+1) := by
  rw [integer,FramePair.natural_frame,List.length_cons]
  refine step (i := .pop false 11 1 4) rfl rfl ?_
  cases h : decide (j < 0) <;>
    exact step (i := .pop false 12 2 2) rfl rfl (omitBody _ _ _)

theorem kept (j : ℤ) (tail acc : Bits) :
    Steps code ⟨0,true :: (integer j ++ tail),[],acc⟩
      ⟨0,tail,[],(integer j).reverse ++ acc⟩ (2*(integer j).length+1) := by
  rw [integer,FramePair.natural_frame,List.length_cons,Nat.mul_succ,List.reverse_cons,
    List.append_assoc,List.singleton_append]
  refine step (i := .pop false 11 1 4) rfl rfl ?_
  cases h : decide (j < 0)
  · refine step (i := .pop false 12 5 6) rfl rfl ?_
    exact step (i := .emit false 7) rfl rfl (copyBody _ _ _)
  · refine step (i := .pop false 12 5 6) rfl rfl ?_
    exact step (i := .emit true 7) rfl rfl (copyBody _ _ _)

end FlatnessBits.LevelFilter
