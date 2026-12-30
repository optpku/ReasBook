/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramePair
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordReader

/-! Prepare two self-delimiting signed integers for a common word width.
Each digit of the first operand leaves a zero on the right stack. Each
digit of the second operand appends a framed zero to the first output.
The second operand is then restored from the right stack in input order. -/
namespace FlatnessBits.PairPadding
open Binary
open ProgramChain (Steps step stop join)

def code : Program :=
  [.pop false 47 1 2, .emit true 3, .emit true 4,
   .emit false 5, .emit true 5, .pop false 47 6 8,
   .emit true 7, .emit false 15, .emit true 9,
   .emit true 10, .emit true 11, .pop false 47 12 13,
   .emit false 14, .emit true 14, .push true false 5,
   .pop false 47 16 17, .push true false 18, .push true true 18,
   .push true false 19, .pop false 47 26 20, .emit true 21,
   .emit false 22, .pop false 47 23 24, .push true false 25,
   .push true true 25, .push true true 19, .emit true 27,
   .emit false 28, .emit true 29, .emit false 30,
   .emit false 31, .pop true 47 36 32, .pop true 47 33 34,
   .push false false 35, .push false true 35, .push false true 31,
   .pop true 47 37 38, .emit false 39, .emit true 39,
   .pop false 42 40 41, .emit false 39, .emit true 39,
   .emit false 43, .emit false 44, .emit false 45,
   .pop true 47 46 46, .emit false 45, .halt]

def tags (x : Bits) := x.flatMap (fun b ↦ [true,b])

theorem tags_append (a b : Bits) : tags (a ++ b) = tags a ++ tags b :=
  List.flatMap_append

theorem first (x tail r acc : Bits) :
    Steps code ⟨5,frame x ++ tail,r,acc⟩
      ⟨15,tail,List.replicate x.length false ++ r,(tags (frame x)).reverse ++ acc⟩
      (7*x.length+3) := by
  induction x generalizing r acc with
  | nil =>
    exact step (i := .pop false 47 6 8) rfl rfl
      (step (i := .emit true 7) rfl rfl
      (step (i := .emit false 15) rfl rfl (stop)))
  | cons b x ih =>
    have eq : tags (frame (b::x)) = true::true::true::b::tags (frame x) := rfl
    rw [eq,List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append,
      show 7*(x.length+1)+3 = 7*x.length+3+7 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · exact step (i := .pop false 47 6 8) rfl rfl
        (step (i := .emit true 9) rfl rfl
        (step (i := .emit true 10) rfl rfl
        (step (i := .emit true 11) rfl rfl
        (step (i := .pop false 47 12 13) rfl rfl
        (step (i := .emit false 14) rfl rfl
        (step (i := .push true false 5) rfl rfl (ih _ _)))))))
    · exact step (i := .pop false 47 6 8) rfl rfl
        (step (i := .emit true 9) rfl rfl
        (step (i := .emit true 10) rfl rfl
        (step (i := .emit true 11) rfl rfl
        (step (i := .pop false 47 12 13) rfl rfl
        (step (i := .emit true 14) rfl rfl
        (step (i := .push true false 5) rfl rfl (ih _ _)))))))

theorem second (y r acc : Bits) :
    Steps code ⟨19,frame y,r,acc⟩
      ⟨31,[],tags y.reverse ++ r,
        false :: ((tags (List.replicate (y.length+2) false)).reverse ++ acc)⟩
      (6*y.length+6) := by
  induction y generalizing r acc with
  | nil =>
    exact step (i := .pop false 47 26 20) rfl rfl
      (step (i := .emit true 27) rfl rfl
      (step (i := .emit false 28) rfl rfl
      (step (i := .emit true 29) rfl rfl
      (step (i := .emit false 30) rfl rfl
      (step (i := .emit false 31) rfl rfl (stop))))))
  | cons b y ih =>
    rw [List.length_cons,show y.length+1+2 = (y.length+2)+1 by omega,
      List.replicate_succ,List.reverse_cons,tags_append,List.append_assoc,
      show 6*(y.length+1)+6 = 6*y.length+6+6 by omega]
    have eq (x : Bits) : tags (false::x) = true::false::tags x := rfl
    simp only [eq,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (i := .pop false 47 26 20) rfl rfl ?_
    cases b
    · exact step (i := .emit true 21) rfl rfl
        (step (i := .emit false 22) rfl rfl
        (step (i := .pop false 47 23 24) rfl rfl
        (step (i := .push true false 25) rfl rfl
        (step (i := .push true true 19) rfl rfl (ih _ _)))))
    · exact step (i := .emit true 21) rfl rfl
        (step (i := .emit false 22) rfl rfl
        (step (i := .pop false 47 23 24) rfl rfl
        (step (i := .push true true 25) rfl rfl
        (step (i := .push true true 19) rfl rfl (ih _ _)))))

theorem restore (y l r acc : Bits) :
    Steps code ⟨31,l,tags y ++ false::r,acc⟩
      ⟨36,tags y.reverse ++ l,r,acc⟩ (4*y.length+1) := by
  induction y generalizing l with
  | nil => exact step (i := .pop true 47 36 32) rfl rfl stop
  | cons b y ih =>
    rw [List.length_cons,List.reverse_cons,tags_append,List.append_assoc,
      show 4*(y.length+1)+1 = 4*y.length+1+4 by omega]
    cases b
    · exact step (i := .pop true 47 36 32) rfl rfl
        (step (i := .pop true 47 33 34) rfl rfl
        (step (i := .push false false 35) rfl rfl
        (step (i := .push false true 31) rfl rfl (ih _))))
    · exact step (i := .pop true 47 36 32) rfl rfl
        (step (i := .pop true 47 33 34) rfl rfl
        (step (i := .push false true 35) rfl rfl
        (step (i := .push false true 31) rfl rfl (ih _))))

theorem copy (l r acc : Bits) :
    Steps code ⟨39,l,r,acc⟩ ⟨45,[],r,false::false::false::(l.reverse ++ acc)⟩
      (2*l.length+4) := by
  induction l generalizing acc with
  | nil =>
    exact step (i := .pop false 42 40 41) rfl rfl
      (step (i := .emit false 43) rfl rfl
      (step (i := .emit false 44) rfl rfl
      (step (i := .emit false 45) rfl rfl (stop))))
  | cons b l ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      show 2*(l.length+1)+4 = 2*l.length+4+2 by omega]
    cases b
    · exact step (i := .pop false 42 40 41) rfl rfl
        (step (i := .emit false 39) rfl rfl (ih _))
    · exact step (i := .pop false 42 40 41) rfl rfl
        (step (i := .emit true 39) rfl rfl (ih _))

theorem finish (n : ℕ) (acc : Bits) :
    execute code (2*n+2) ⟨45,[],List.replicate n false,acc⟩ =
      some (acc.reverse ++ List.replicate n false,2*n+2) := by
  induction n generalizing acc with
  | zero => rw [List.replicate_zero,List.append_nil]; rfl
  | succ n ih =>
    have h : Steps code ⟨45,[],List.replicate (n+1) false,acc⟩
        ⟨45,[],List.replicate n false,false::acc⟩ 2 := by
      exact step (i := .pop true 47 46 46) rfl rfl
        (step (i := .emit false 45) rfl rfl (stop))
    rw [show 2*(n+1)+2 = 2*n+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,
      List.replicate_succ] using h (ih _)

end FlatnessBits.PairPadding
