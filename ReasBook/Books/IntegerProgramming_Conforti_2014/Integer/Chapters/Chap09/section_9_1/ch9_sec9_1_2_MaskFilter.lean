/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ProjectionPairs

/-! A reversed mask is loaded onto the right stack. Each mask bit selects
one pass through the next left frame, either skipping it or emitting it. -/
namespace FlatnessBits.MaskFilter
open Binary Polynomial ProjectionPairs
open ProgramChain (Steps step stop)

def code : Program :=
  [.pop false 13 4 1, .pop false 13 2 3, .push true false 0, .push true true 0,
   .pop true 13 5 7, .pop false 13 4 6, .pop false 13 5 5,
   .pop false 13 8 9, .emit false 4, .emit true 10, .pop false 13 11 12,
   .emit false 7, .emit true 7, .halt]

def routine : BitRoutine :=
  ⟨code,fun n ↦ 2*n+1,⟨2*X+1,fun n ↦ by simp⟩⟩

private theorem load (x y r : Bits) :
    Steps code ⟨0,frame y ++ x,r,[]⟩ ⟨4,x,y.reverse ++ r,[]⟩ (3 * y.length + 1) := by
  induction y generalizing r with
  | nil => exact step (i := .pop false 13 4 1) rfl rfl stop
  | cons b y ih =>
    rw [List.length_cons, show 3*(y.length+1)+1 = 3*y.length+1+3 by omega,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    refine step (i := .pop false 13 4 1) rfl rfl ?_
    refine step (i := .pop false 13 2 3) rfl rfl ?_
    cases b
    · exact step (i := .push true false 0) rfl rfl (ih _)
    · exact step (i := .push true true 0) rfl rfl (ih _)

private theorem skip (x tail bs acc : Bits) :
    Steps code ⟨5,frame x ++ tail,bs,acc⟩ ⟨4,tail,bs,acc⟩ (frame x).length := by
  induction x with
  | nil => exact step (i := .pop false 13 4 6) rfl rfl stop
  | cons b x ih =>
    refine step (i := .pop false 13 4 6) rfl rfl ?_
    refine step (i := .pop false 13 5 5) rfl rfl ?_
    cases b <;> exact ih

private theorem copy (x tail bs acc : Bits) :
    Steps code ⟨7,frame x ++ tail,bs,acc⟩
      ⟨4,tail,bs,(frame x).reverse ++ acc⟩ (2 * (frame x).length) := by
  induction x generalizing acc with
  | nil =>
    refine step (i := .pop false 13 8 9) rfl rfl ?_
    exact step (i := .emit false 4) rfl rfl stop
  | cons b x ih =>
    simp only [frame,List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*((frame x).length+1+1) = 2*(frame x).length+4 by omega]
    refine step (i := .pop false 13 8 9) rfl rfl ?_
    refine step (i := .emit true 10) rfl rfl ?_
    refine step (i := .pop false 13 11 12) rfl rfl ?_
    cases b
    · exact step (i := .emit false 7) rfl rfl (ih _)
    · exact step (i := .emit true 7) rfl rfl (ih _)

private def work (bs : Bits) (xs : List Bits) :=
  2 + bs.length + (xs.flatMap frame).length + ((keep bs xs).flatMap frame).length

private theorem scan (bs : Bits) (xs : List Bits) (h : bs.length = xs.length) (acc : Bits) :
    execute code (work bs xs) ⟨4,xs.flatMap frame,bs,acc⟩ =
      some (acc.reverse ++ (keep bs xs).flatMap frame,work bs xs) := by
  induction bs generalizing xs acc with
  | nil =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp h.symm
    simp only [keep,List.flatMap_nil,List.append_nil]
    rfl
  | cons b bs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have h' := Nat.succ.inj h
      cases b
      · have ht := skip x (xs.flatMap frame) bs acc
        have hs := step (i := .pop true 13 5 7) (s := ⟨4,frame x ++ xs.flatMap frame,false::bs,acc⟩)
          rfl rfl ht
        have he : work (false::bs) (x::xs) = work bs xs + ((frame x).length+1) := by
          simp [work,keep]
          omega
        rw [he]
        simpa only [keep,Bool.false_eq_true,↓reduceIte,List.flatMap_cons] using hs (ih xs h' acc)
      · have ht := copy x (xs.flatMap frame) bs acc
        have hs := step (i := .pop true 13 5 7) (s := ⟨4,frame x ++ xs.flatMap frame,true::bs,acc⟩)
          rfl rfl ht
        have he : work (true::bs) (x::xs) = work bs xs + (2*(frame x).length+1) := by
          simp [work,keep]
          omega
        rw [he]
        simpa only [keep,↓reduceIte,List.flatMap_cons,List.reverse_append,List.reverse_reverse,
          List.append_assoc] using hs (ih xs h' _)

def cost (bs : Bits) (xs : List Bits) :=
  4*bs.length + 3 + (xs.flatMap frame).length + ((keep bs xs).flatMap frame).length

theorem execution (bs : Bits) (xs : List Bits) (h : bs.length = xs.length) :
    run code (frame bs.reverse ++ xs.flatMap frame) (cost bs xs) =
      some ((keep bs xs).flatMap frame,cost bs xs) := by
  have hl := load (xs.flatMap frame) bs.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at hl
  rw [show cost bs xs = work bs xs + (3*bs.length+1) by unfold work cost; omega]
  exact hl (scan bs xs h [])

private theorem shorter (bs : Bits) (xs : List Bits) :
    ((keep bs xs).flatMap frame).length ≤ (xs.flatMap frame).length := by
  induction bs generalizing xs with
  | nil => simp [keep]
  | cons b bs ih =>
    cases xs with
    | nil => simp [keep]
    | cons x xs =>
      specialize ih xs
      cases b <;> simp only [keep,Bool.false_eq_true,↓reduceIte,List.flatMap_cons,
        List.length_append] <;> omega

theorem emits (bs : Bits) (xs : List Bits) (h : bs.length = xs.length) :
    routine.Emits (frame bs.reverse ++ xs.flatMap frame) ((keep bs xs).flatMap frame) := by
  refine ⟨_,run_mono (execution bs xs h) ?_⟩
  simp only [routine,cost,List.length_append,SignedSum.frame_size,List.length_reverse]
  have := shorter bs xs
  omega

end FlatnessBits.MaskFilter
