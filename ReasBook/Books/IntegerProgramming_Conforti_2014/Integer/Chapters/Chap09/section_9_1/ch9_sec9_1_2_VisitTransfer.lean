/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReturnSearch

/-! Post-visit transition. The left stack holds the tagged result of
the visit. The right stack retains the rest of the queue. A successful
visit never reads the right stack. A pending visit drains both stacks
in order, without a separate append or inspection of the suffix. -/
namespace FlatnessBits.VisitTransfer
open ProgramChain

def code : Program :=
  [.pop false 12 1 2,.emit false 3,.emit true 6,
   .pop false 12 4 5,.emit false 3,.emit true 3,
   .pop false 9 7 8,.emit false 6,.emit true 6,
   .pop true 12 10 11,.emit false 9,.emit true 9,.halt]

theorem finish (xs ys acc : Bits) :
    execute code (2*xs.length+2) ⟨3,xs,ys,acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rw [List.append_nil];rfl
  | cons x xs ih =>
    have h : Steps code ⟨3,x::xs,ys,acc⟩ ⟨3,xs,ys,x::acc⟩ 2 := by
      cases x <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1)+2=2*xs.length+2+2 by omega]
    simpa using h (ih _)

theorem suffix (ys acc : Bits) :
    execute code (2*ys.length+2) ⟨9,[],ys,acc⟩ =
      some (acc.reverse ++ ys,2*ys.length+2) := by
  induction ys generalizing acc with
  | nil => rw [List.append_nil];rfl
  | cons y ys ih =>
    have h : Steps code ⟨9,[],y::ys,acc⟩ ⟨9,[],ys,y::acc⟩ 2 := by
      cases y <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(ys.length+1)+2=2*ys.length+2+2 by omega]
    simpa using h (ih _)

theorem pending (xs ys acc : Bits) :
    let t := 2*(xs.length+ys.length)+3
    execute code t ⟨6,xs,ys,acc⟩ = some (acc.reverse ++ (xs ++ ys),t) := by
  dsimp only
  induction xs generalizing acc with
  | nil =>
    have h : Steps code ⟨6,[],ys,acc⟩ ⟨9,[],ys,acc⟩ 1 := step rfl rfl stop
    simpa using h (suffix ys acc)
  | cons x xs ih =>
    have h : Steps code ⟨6,x::xs,ys,acc⟩ ⟨6,xs,ys,x::acc⟩ 2 := by
      cases x <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1+ys.length)+3=2*(xs.length+ys.length)+3+2 by omega]
    simpa using h (ih _)

def word (tail : Bits) : Sum Bits Bits → Bits
  | .inl xs => false :: xs
  | .inr xs => true :: (xs ++ tail)

def elapsed (tail : Bits) : Sum Bits Bits → ℕ
  | .inl xs => 2*xs.length+4
  | .inr xs => 2*(xs.length+tail.length)+5

theorem execution (a : Sum Bits Bits) (ys : Bits) :
    execute code (elapsed ys a) ⟨0,QueueReturn.wire a,ys,[]⟩ = some (word ys a,elapsed ys a) := by
  cases a with
  | inl xs =>
    have h : Steps code ⟨0,false::xs,ys,[]⟩ ⟨3,xs,ys,[false]⟩ 2 := step rfl rfl (step rfl rfl stop)
    exact h (finish xs ys [false])
  | inr xs =>
    have h : Steps code ⟨0,true::xs,ys,[]⟩ ⟨6,xs,ys,[true]⟩ 2 := step rfl rfl (step rfl rfl stop)
    exact h (pending xs ys [true])

theorem tagged (a : Sum Bits Bits) : FrameGate.tag a = (QueueReturn.wire a,2) := by
  cases a <;> exact FrameGate.marked _ _

def send (a : Sum Bits Bits) (ys : Bits) : Bits × ℕ :=
  let v := FrameGate.tag a
  TotalRun.followAcc code ⟨0,v.1,ys,[]⟩ (by
    refine ⟨elapsed ys a,?_⟩
    simp only [v,tagged,execution,Option.isSome_some]) v.2

theorem sent (a : Sum Bits Bits) (ys : Bits) :
    send a ys = (word ys a,2+elapsed ys a) := by
  unfold send
  have he : execute code (elapsed ys a) ⟨0,(FrameGate.tag a).1,ys,[]⟩ =
      some (word ys a,elapsed ys a) := by rw [tagged];exact execution a ys
  exact (TotalRun.accumulated _ he _).trans (by rw [tagged])

end FlatnessBits.VisitTransfer
