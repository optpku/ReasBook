/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TableInput

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSigns

/-! Classify a rational in its variable-width record. The canonical
numerator has one bit precisely for zero. Otherwise the final bit
selects the strict sign. Unread denominator bits are local to the field. -/
namespace FlatnessBits.RecordSign
open Binary Polynomial FramePair

def code : Program :=
  [.pop false 15 15 1, .pop false 15 2 2, .pop false 15 6 3,
   .pop false 15 4 5, .pop false 15 9 3, .pop false 15 12 3,
   .emit false 7, .emit false 8, .emit true 15,
   .emit true 10, .emit false 11, .emit false 15,
   .emit false 13, .emit true 14, .emit false 15, .halt]

def result (q : ℚ) : Bits := [decide (0 < q),decide (q < 0),decide (q = 0)]

def verdict (xs : Bits) : Bits :=
  let b := xs.reverse.headD false
  if xs.length = 1 then [false,false,true] else [!b,b,false]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1,a.2+1)

private theorem scan (b : Bool) (xs tail : Bits) :
    let s := (b::xs).reverse.headD false
    execute code (2*xs.length+5) ⟨if b then 5 else 4,frame xs ++ tail,[],[]⟩ =
      some ([!s,s,false],2*xs.length+5) := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons c xs ih =>
    have he (f : ℕ) :
        execute code (f+2) ⟨if b then 5 else 4,frame (c::xs) ++ tail,[],[]⟩ =
          tick (tick (execute code f ⟨if c then 5 else 4,frame xs ++ tail,[],[]⟩)) := by
      cases b <;> cases c <;> rfl
    have ht : (b::c::xs).reverse.headD false = (c::xs).reverse.headD false := by
      rw [List.reverse_cons]
      cases hr : (c::xs).reverse with
      | nil => simp at hr
      | cons => rfl
    rw [List.length_cons,show 2*(xs.length+1)+5 = 2*xs.length+5+2 by omega,he,ih,ht]
    rfl

theorem bits (b : Bool) (xs tail : Bits) :
    run code (frame (b::xs) ++ tail) (2*(b::xs).length+5) =
      some (verdict (b::xs),2*(b::xs).length+5) := by
  cases xs with
  | nil => cases b <;> rfl
  | cons c xs =>
    have he (f : ℕ) :
        run code (frame (b::c::xs) ++ tail) (f+4) =
          tick (tick (tick (tick (execute code f
            ⟨if c then 5 else 4,frame xs ++ tail,[],[]⟩)))) := by cases b <;> cases c <;> rfl
    have ht : (b::c::xs).reverse.headD false = (c::xs).reverse.headD false := by
      rw [List.reverse_cons]
      cases hr : (c::xs).reverse with
      | nil => simp at hr
      | cons => rfl
    rw [show 2*(b::c::xs).length+5 = 2*xs.length+5+4 by simp; omega,he,scan,verdict,ht,
      if_neg (show (b::c::xs).length ≠ 1 by simp)]
    rfl

theorem correct (q : ℚ) :
    verdict (word (EncodingSize.integer q.num) q.num) = result q := by
  rw [verdict,word_length,SignedOutput.sign,decode_word _ _ le_rfl,EncodingSize.integer_eq]
  have hn : q.num < 0 ↔ q < 0 := by rw [← not_le,← not_le (a := (0 : ℚ)),Rat.num_nonneg]
  rcases lt_trichotomy q 0 with h | h | h
  · have hz := (hn.mpr h).ne
    simp [result,h,h.ne,h.not_gt,hn,Nat.size_eq_zero,Int.natAbs_eq_zero,hz]
  · subst q; rfl
  · have hz := (Rat.num_pos.mpr h).ne'
    simp [result,h,h.ne',h.not_gt,hn,Nat.size_eq_zero,Int.natAbs_eq_zero,hz]

noncomputable def solver : Solver := ⟨code,2*X+5⟩

theorem produces (q : ℚ) : solver.Produces (record q) (result q) := by
  let w := word (EncodingSize.integer q.num) q.num
  have hw : w ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [w,EncodingSize.integer_eq] at this
  have he : run code (record q) (2*w.length+5) = some (result q,2*w.length+5) := by
    rw [← correct,record]
    change run code (frame w ++ _) _ = some (verdict w,_)
    cases h : w with
    | nil => exact (hw h).elim
    | cons b xs => exact bits b xs _
  refine ⟨_,run_mono he ?_⟩
  simp only [solver,eval_add,eval_mul,eval_ofNat,eval_X,record,List.length_append,
    SignedSum.frame_size,w]
  omega

theorem projection (q : ℚ) :
    (ProjectionSigns.classify q).map (fun z ↦ [z.1,z.2.1,z.2.2.1]) = some (result q) := by
  rw [ProjectionSigns.classify_spec]
  rfl

end FlatnessBits.RecordSign
