/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_JobFields

namespace FlatnessBits.JobCycle
open Binary JobStack JobFields
open ProgramChain (Steps step stop join)
open PortBatch (Pair pack)
open DescentWriter (put)

def charge (p a b : Bits) := 10*p.length+6*a.length+4*b.length+10

theorem enter (p a t w : Bits) :
    Steps code ⟨4,frame a ++ t,p.reverse,w⟩
      ⟨13,frame p ++ (frame a ++ t),[],w⟩ (3*p.length+4) := by
  cases a with
  | nil => exact start _ _ _ false
  | cons b a => exact start _ (b :: (frame a ++ t)) _ true

theorem record (p a b t w : Bits) :
    Steps code ⟨4,frame a ++ (frame b ++ t),p.reverse,w⟩
      ⟨4,t,p.reverse,(LevelRecord.job p a b).reverse ++ w⟩ (charge p a b) := by
  have h := join (enter p a (frame b ++ t) w) (matrix p _ [] w)
  rw [List.append_nil] at h
  have j := join (join h (shift a _ _ _)) (JobFields.close b t _ _)
  rw [LevelRecord.job,nested_frame,← List.append_nil a,nested_frame]
  simp only [List.append_nil,frame,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append]
  rw [show charge p a b = 3*p.length+4+(7*p.length+1)+(6*a.length+1)+(4*b.length+4)
    by unfold charge; omega]
  exact j

def total (p : Bits) : List Pair → ℕ
  | [] => 0
  | (a,b)::xs => charge p a b + total p xs

theorem batch (p w : Bits) (xs : List Pair) :
    Steps code ⟨4,pack xs,p.reverse,w⟩
      ⟨4,[],p.reverse,(put p xs).reverse ++ w⟩ (total p xs) := by
  induction xs generalizing w with
  | nil => exact stop
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [total,pack,show put p ((a,b)::xs) = LevelRecord.job p a b ++ put p xs by rfl,
      List.reverse_append,List.append_assoc]
    exact join (record p a b _ w) (ih _)

def cost (p : Bits) (xs : List Pair) := 3*p.length+1+total p xs+2

theorem exact_run (p : Bits) (xs : List Pair) :
    run code (frame p ++ pack xs) (cost p xs) = some (put p xs,cost p xs) := by
  have h := JobStack.load p (pack xs) [] []
  rw [List.append_nil] at h
  have g := join h (batch p [] xs)
  rw [List.append_nil] at g
  have hh : execute code 2 ⟨4,[],p.reverse,(put p xs).reverse⟩ = some (put p xs,2) := by
    conv => rhs; rw [← List.reverse_reverse (put p xs)]
    rfl
  rw [cost,Nat.add_comm _ 2]
  exact g hh

end FlatnessBits.JobCycle
