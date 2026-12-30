/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualFrame
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutineRun

/-! Writers used at record boundaries. The first starts with the two
field words on opposite stacks. The second starts with a single raw
payload and emits the self-delimiting frame, including its final zero.
The counters are obtained from execution, not the bounds. -/
namespace FlatnessBits.QueueFields
open Binary ProgramChain

def code : Program :=
  [.pop false 3 1 2, .emit false 0, .emit true 0,
   .pop true 6 4 5, .emit false 3, .emit true 3, .halt]

private theorem right (ys acc : Bits) :
    execute code (2*ys.length+2) ⟨3,[],ys,acc⟩ =
      some (acc.reverse ++ ys,2*ys.length+2) := by
  induction ys generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b ys ih =>
    have hs : Steps code ⟨3,[],b :: ys,acc⟩ ⟨3,[],ys,b :: acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(ys.length+1)+2 = 2*ys.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hs (ih _)

theorem execution (xs ys acc : Bits) :
    execute code (2*(xs.length+ys.length)+3) ⟨0,xs,ys,acc⟩ =
      some (acc.reverse ++ (xs ++ ys),2*(xs.length+ys.length)+3) := by
  induction xs generalizing acc with
  | nil =>
    have h : Steps code ⟨0,[],ys,acc⟩ ⟨3,[],ys,acc⟩ 1 := step rfl rfl stop
    simpa using h (right ys acc)
  | cons b xs ih =>
    have h : Steps code ⟨0,b :: xs,ys,acc⟩ ⟨0,xs,ys,b :: acc⟩ 2 := by
      cases b <;> exact step rfl rfl (step rfl rfl stop)
    rw [List.length_cons,show 2*(xs.length+1+ys.length)+3 =
      2*(xs.length+ys.length)+3+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,
      List.cons_append] using h (ih _)

abbrev Output := Bits × ℕ

def cat (a b : Output) : Output :=
  let r := (execute code (2*(a.1.length+b.1.length)+3) ⟨0,a.1,b.1,[]⟩).get
    (by rw [execution]; rfl)
  (r.1,a.2+b.2+r.2)

theorem cat_spec (x y : Bits) (t u : ℕ) :
    cat (x,t) (y,u) = (x ++ y,t+u+(2*(x.length+y.length)+3)) := by
  simp [cat,execution]

def frameCode : Program :=
  [.pop false 5 1 2, .emit true 3, .emit true 4, .emit false 0, .emit true 0,
   .emit false 6, .halt]

theorem frame_run (xs acc : Bits) :
    execute frameCode (3*xs.length+3) ⟨0,xs,[],acc⟩ =
      some (acc.reverse ++ frame xs,3*xs.length+3) := by
  induction xs generalizing acc with
  | nil => rw [frame,← List.reverse_cons]; rfl
  | cons b xs ih =>
    have h : Steps frameCode ⟨0,b :: xs,[],acc⟩ ⟨0,xs,[],b :: true :: acc⟩ 3 := by
      cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
    rw [List.length_cons,show 3*(xs.length+1)+3 = 3*xs.length+3+3 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,frame] using h (ih _)

def framed (xs : Bits) : Output :=
  (execute frameCode (3*xs.length+3) ⟨0,xs,[],[]⟩).get (by rw [frame_run]; rfl)

theorem framed_spec (xs : Bits) : framed xs = (frame xs,3*xs.length+3) := by
  simp [framed,frame_run]

def field (e : Option Bits) : Output :=
  let (xs,t) := framed (e.getD [])
  let (ys,u) := RoutineRun.attach [e.isSome] xs
  (ys,t+u)

theorem field_spec (e : Option Bits) :
    field e = (ResidualFrame.pack e,7*e.elim 0 List.length+8) := by
  cases e <;> simp [field,framed_spec,RoutineRun.attached,ResidualFrame.pack,
    SystemFrames.frame_length]
  omega

end FlatnessBits.QueueFields
