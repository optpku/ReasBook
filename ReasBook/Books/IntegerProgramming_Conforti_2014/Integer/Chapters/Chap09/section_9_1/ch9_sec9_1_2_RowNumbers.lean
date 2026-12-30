/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StageReduction

namespace FlatnessBits.RowNumbers
open Binary Polynomial
open ProgramChain (Steps step stop join)
open PortBatch (Pair pack)

def marks (i : ℕ) := List.replicate i true
def pair (i : ℕ) : Pair := ([],marks i)

def code : Program :=
  [.pop false 11 1 1, .emit false 2, .push false false 3,
   .pop true 7 4 4, .emit true 5, .emit true 6, .push false true 3,
   .pop false 11 9 8, .push true true 7,
   .emit false 10, .push true true 0, .halt]

theorem inc (i : ℕ) : marks (i+1) = true :: marks i := List.replicate_succ

theorem last (i : ℕ) : marks (i+1) = marks i ++ [true] :=
  List.replicate_add i 1 true

theorem sweep (i : ℕ) (x w : Bits) :
    Steps code ⟨3,x,marks i,w⟩ ⟨7,marks i ++ x,[], marks (2*i) ++ w⟩ (4*i+1) := by
  induction i generalizing x w with
  | zero => exact step (i := .pop true 7 4 4) rfl rfl stop
  | succ i ih =>
    nth_rw 1 [inc i]
    rw [last i, List.append_assoc, show 2*(i+1) = 2*i+1+1 by omega,
      last (2*i+1), last (2*i), List.append_assoc, List.append_assoc,
      show 4*(i+1)+1 = 4*i+1+4 by omega]
    exact step (i := .pop true 7 4 4) rfl rfl (step (i := .emit true 5) rfl rfl
      (step (i := .emit true 6) rfl rfl (step (i := .push false true 3) rfl rfl (ih _ _))))

theorem back (i j : ℕ) (x w : Bits) :
    Steps code ⟨7,marks i ++ false :: x,marks j,w⟩
      ⟨9,x,marks (i+j),w⟩ (2*i+1) := by
  induction i generalizing j with
  | zero => rw [zero_add]; exact step (i := .pop false 11 9 8) rfl rfl stop
  | succ i ih =>
    rw [inc,show i+1+j = i+(j+1) by omega, show 2*(i+1)+1 = 2*i+1+2 by omega]
    exact step (i := .pop false 11 9 8) rfl rfl (step (i := .push true true 7) rfl rfl (ih _))

theorem one (i : ℕ) (x w : Bits) :
    Steps code ⟨0,true :: x,marks i,w⟩
      ⟨0,x,marks (i+1),false :: (marks (2*i) ++ false :: w)⟩ (6*i+7) := by
  have h := join (sweep i (false :: x) (false :: w)) (back i 0 x _)
  have g : Steps code ⟨9,x,marks i,marks (2*i) ++ false :: w⟩
      ⟨0,x,marks (i+1),false :: (marks (2*i) ++ false :: w)⟩ 2 :=
    step (i := .emit false 10) rfl rfl (step (i := .push true true 0) rfl rfl stop)
  rw [show 6*i+7 = (4*i+1+(2*i+1)+2)+3 by omega]
  exact step (i := .pop false 11 1 1) rfl rfl (step (i := .emit false 2) rfl rfl
    (step (i := .push false false 3) rfl rfl (join h g)))

theorem framed (i : ℕ) : frame (marks i) = marks (2*i) ++ [false] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [inc i,show 2*(i+1) = 2*i+1+1 by omega,inc,inc]
    exact congrArg (fun x => true :: true :: x) ih

def pairs (k m : ℕ) := List.ofFn (fun j : Fin m => pair (k+j.val))

theorem head (k m : ℕ) : pairs k (m+1) = pair k :: pairs (k+1) m := by
  rw [pairs,List.ofFn_succ,pairs]
  simp only [Fin.val_zero,add_zero,Fin.val_succ,add_assoc,add_comm _ 1,add_left_comm]

def ticks (k m : ℕ) := 6*k*m + 3*m*m + 4*m + 2

theorem loop (k m : ℕ) (w : Bits) :
    execute code (ticks k m) ⟨0,marks m,marks k,w⟩ =
      some (w.reverse ++ pack (pairs k m),ticks k m) := by
  induction m generalizing k w with
  | zero =>
    rw [show ticks k 0 = 2 by simp [ticks],show pack (pairs k 0) = [] by rfl,List.append_nil]
    rfl
  | succ m ih =>
    have h := one k (marks m) w (ih (k+1) _)
    rw [inc m,head, pair,pack,framed,show ticks k (m+1) = ticks (k+1) m + (6*k+7) by
      unfold ticks; ring]
    simpa only [List.reverse_cons,List.reverse_append,List.reverse_replicate,
      marks,List.append_assoc,List.singleton_append,frame] using h

def machine : BitRoutine where
  code := code
  fuel := ticks 0
  polynomial := ⟨3*X*X + 4*X + 2, by intro m; simp [ticks]⟩

theorem emits (m : ℕ) : machine.Emits (marks m) (pack (pairs 0 m)) := by
  refine ⟨ticks 0 m,?_⟩
  change run code (marks m) (ticks 0 (marks m).length) = _
  rw [show (marks m).length = m by simp [marks]]
  exact loop 0 m []

end FlatnessBits.RowNumbers
