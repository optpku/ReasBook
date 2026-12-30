/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueuePathWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueSystem

/-! Execute the component writers for every new queue entry. Framing
the prefix, prepending it, and copying the retained suffix are charged.
Host conversion to words, supplying stacks and dispatch remain separate. -/
namespace FlatnessBits.QueueOutput
open Polynomial Binary LiftPath BranchTape QueueFields QueueBuild
open ResidualStorage (record encode)
variable {k : ℕ}

abbrev systemWord := QueueSystem.emit

theorem system_spec (s : SystemReader.Input) : Writes (systemWord s) s.encode QueueSystem.budget :=
  QueueSystem.certified s

theorem field_bound (e : Option Bits) : Writes (field e) (ResidualFrame.pack e) (4*X) := by
  refine ⟨_,field_spec e,?_⟩
  rw [eval_mul,eval_X,eval_ofNat,ResidualFrame.length]
  omega

def item (r : Residual k) : Output :=
  cat (cat (systemWord r.s) (QueuePathWriter.emit r.path)) (field r.ellipsoid)

noncomputable def itemBound : Polynomial ℕ :=
  pair (pair QueueSystem.budget (limit SignedOutput.bound)) (4*X)

theorem item_spec (r : Residual k) : Writes (item r) (record r) itemBound :=
  combine (combine (system_spec _) (QueuePathWriter.certified _)) (field_bound _)

def emit (ts : Queue k) := QueueBuild.collect item ts

theorem certified (ts : Queue k) : Writes (emit ts) (encode ts) (limit itemBound) := by
  apply writes item record item_spec
  intro a ha
  exact ResidualStorage.nonempty a [] (by rw [ha]; rfl)

/-- Place the frame and suffix on opposite stacks and actually run
the join before starting the one-stack prefix reader. -/
def assemble (xs ys : Bits) : Output :=
  let z := framed xs
  let a := (execute QueueFields.code (2*(z.1.length+ys.length)+3) ⟨0,z.1,ys,[]⟩).get
    (by rw [QueueFields.execution]; rfl)
  (a.1,z.2+a.2)

theorem assembled (xs ys : Bits) :
    assemble xs ys = (frame xs ++ ys,7*xs.length+2*ys.length+8) := by
  simp only [assemble,framed_spec,QueueFields.execution]
  simp [SystemFrames.frame_length]
  omega

def push (xs ys : Bits) : Output :=
  let a := assemble xs ys
  let v := (run QueuePrepend.routine.code a.1 (QueuePrepend.routine.fuel a.1.length)).get
    (by simp only [a,assembled,QueuePrepend.execution]; rfl)
  (v.1,a.2+v.2)

theorem pushed (xs ys : Bits) : push xs ys =
    (xs ++ ys,10*xs.length+4*ys.length+11) := by
  simp [push,assembled,QueuePrepend.execution,-List.length_append]
  omega

def store (ts : Queue k) (suffix : Bits) : Output :=
  let (xs,t) := emit ts
  let (ys,u) := push xs suffix
  (ys,t+u)

def debit (ts rs : Queue k) :=
  (emit ts).2 + (10*(encode ts).length+4*(encode rs).length+11)

theorem stored (ts rs : Queue k) :
    store ts (encode rs) = (encode (ts ++ rs),debit ts rs) := by
  obtain ⟨t,ht,_⟩ := certified ts
  simp only [store,debit,ht,pushed]
  simp [encode]

noncomputable def budget (k : ℕ) : Polynomial ℕ :=
  (limit itemBound).comp (C (ResidualStorage.factor k)*X) +
    (C (10 * ResidualStorage.factor k)*X+11)

theorem charge (ts rs : Queue k) : debit ts rs ≤ (budget k).eval (storage (ts ++ rs)) := by
  obtain ⟨t,ht,hb⟩ := certified ts
  have hm := ResidualStorage.length (ts ++ rs)
  rw [show encode (ts ++ rs) = encode ts ++ encode rs by simp [encode],List.length_append] at hm
  rw [debit,ht,budget,eval_add,eval_comp,eval_mul,eval_C,eval_X]
  refine Nat.add_le_add (hb.trans (evalMono _ ((Nat.le_add_right _ _).trans hm))) ?_
  rw [eval_add,eval_mul,eval_ofNat,eval_X,eval_C,Nat.mul_assoc]
  omega

end FlatnessBits.QueueOutput
