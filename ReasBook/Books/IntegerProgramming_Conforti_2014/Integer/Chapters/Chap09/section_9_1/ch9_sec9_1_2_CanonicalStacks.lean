/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueSystem
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadDigits

/-! Preserve the input on the left stack while emitting a complete copy.
After re-encoding, check both words by paired pops, including simultaneous
end-of-input. Staging a returned stack for a new call remains external. -/
namespace FlatnessBits.CanonicalStacks
open ReadDigits (trace)
open ProgramChain (Steps step stop)

def copier : Program :=
  [.pop false 5 1 2, .emit false 3, .emit true 4, .push true false 0,
   .push true true 0, .pop true 8 6 7, .push false false 5, .push false true 5, .halt]

private def inc (p : Option (Bits × Bits × ℕ)) := do
  let (a,b,t) ← p
  return (a,b,t+1)

private theorem back (ys xs acc : Bits) :
    trace copier (2*ys.length+2) ⟨5,xs,ys,acc⟩ =
      some (acc.reverse,ys.reverse ++ xs,2*ys.length+2) := by
  induction ys generalizing xs with
  | nil => rfl
  | cons b ys ih =>
    let f := 2*ys.length+2
    have e : trace copier (f+2) ⟨5,xs,b :: ys,acc⟩ =
        inc (inc (trace copier f ⟨5,b :: xs,ys,acc⟩)) := by cases b <;> rfl
    rw [List.length_cons,show 2*(ys.length+1)+2 = f+2 by unfold f; omega,e]
    unfold f
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

private theorem forward (xs acc : Bits) :
    trace copier (5*xs.length+2*acc.length+3) ⟨0,xs,acc,acc⟩ =
      some (acc.reverse ++ xs,acc.reverse ++ xs,5*xs.length+2*acc.length+3) := by
  induction xs generalizing acc with
  | nil =>
    have e : trace copier (2*acc.length+2+1) ⟨0,[],acc,acc⟩ =
        inc (trace copier (2*acc.length+2) ⟨5,[],acc,acc⟩) := rfl
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add,← show 2*acc.length+2+1 = 2*acc.length+3 from rfl,e,back,List.append_nil]
    rfl
  | cons b xs ih =>
    let f := 5*xs.length+2*(b::acc).length+3
    have e : trace copier (f+3) ⟨0,b::xs,acc,acc⟩ =
        inc (inc (inc (trace copier f ⟨0,xs,b::acc,b::acc⟩))) := by cases b <;> rfl
    rw [List.length_cons,show 5*(xs.length+1)+2*acc.length+3 = f+3 by
      unfold f; rw [List.length_cons]; omega,e]
    unfold f
    rw [ih,List.reverse_cons,List.append_assoc]
    rfl

def copy (xs : Bits) := trace copier (5*xs.length+3) ⟨0,xs,[],[]⟩

theorem copied (xs : Bits) : copy xs = some (xs,xs,5*xs.length+3) := by
  simpa [copy] using forward xs []

def code : Program :=
  [.pop false 3 1 2, .pop true 5 0 5, .pop true 5 5 0, .pop true 4 5 5,
   .emit true 6, .emit false 6, .halt]

private theorem compare_bits (xs ys : Bits) :
    ∃ t, execute code (2*xs.length+4) ⟨0,xs,ys,[]⟩ =
      some ([decide (xs = ys)], t) ∧ t ≤ 2*xs.length+4 ∧ (xs = ys → t = 2*xs.length+4) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨4,rfl,le_rfl,fun _ ↦ rfl⟩
    | cons b ys => cases b <;> exact ⟨4,rfl,le_rfl,fun _ ↦ rfl⟩
  | cons b xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+4 = 2*xs.length+4+2 by omega]
    cases ys with
    | nil =>
      cases b <;> exact ⟨4,rfl,by omega,by simp⟩
    | cons c ys =>
      by_cases eq : b = c
      · subst c
        obtain ⟨t,ht,hb,he⟩ := ih ys
        have h : Steps code ⟨0,b::xs,b::ys,[]⟩ ⟨0,xs,ys,[]⟩ 2 := by
          cases b <;> exact step rfl rfl (step rfl rfl stop)
        refine ⟨t+2,?_,by omega,?_⟩
        · simpa using h ht
        · intro hxy
          rw [he (List.cons.inj hxy).2]
      · cases b <;> cases c <;> first | contradiction | exact ⟨4,rfl,by omega,by simp⟩

def check (xs ys : Bits) : Option (Bool × ℕ) := do
  let ([b],t) ← execute code (2*xs.length+4) ⟨0,xs,ys,[]⟩ | none
  return (b,t)

theorem checked (xs ys : Bits) : ∃ t, check xs ys = some (decide (xs = ys), t) ∧
    t ≤ 2*xs.length+4 ∧ (xs = ys → t = 2*xs.length+4) := by
  obtain ⟨t,ht,hb,he⟩ := compare_bits xs ys
  exact ⟨t,by simp [check,ht],hb,he⟩

end FlatnessBits.CanonicalStacks
