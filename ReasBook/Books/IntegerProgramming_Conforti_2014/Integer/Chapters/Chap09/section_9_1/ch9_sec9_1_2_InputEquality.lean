/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFrame

/-! Compare bit strings by framing a reversed copy of the first argument,
then comparing the restored first argument with the unframed second.
Instruction counts cover both programs. The host joins their inputs. -/
namespace FlatnessBits.InputEquality
open Binary

def frameCode : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0,
   .pop true 8 4 5, .emit true 6, .emit true 7,
   .emit false 3, .emit true 3, .emit false 9, .halt]

def code : Program :=
  [.pop false 9 4 1, .pop false 9 2 3, .push true false 0, .push true true 0,
   .pop true 7 5 6, .pop false 9 4 9, .pop false 9 9 4, .pop false 8 9 9,
   .emit true 10, .emit false 10, .halt]

def check (x y : Bits) : Option (Bool × ℕ) := do
  let (s,t) ← run frameCode x (5*x.length + 4)
  let ([b],u) ← run code (s ++ y) (5*x.length + 5) | none
  return (b,t+u)

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let p ← r
  return (p.1, p.2 + 1)

private theorem output (xs acc : Bits) :
    execute frameCode (3 * xs.length + 3) ⟨3,[],xs,acc⟩ =
      some (acc.reverse ++ frame xs, 3 * xs.length + 3) := by
  induction xs generalizing acc with
  | nil => rw [frame, ← List.reverse_cons]; rfl
  | cons b xs ih =>
    let f := 3 * xs.length + 3
    have e : execute frameCode (f + 3) ⟨3,[],b :: xs,acc⟩ =
        tick (tick (tick (execute frameCode f ⟨3,[],xs,b :: true :: acc⟩))) := by cases b <;> rfl
    rw [List.length_cons, show 3 * (xs.length + 1) + 3 = f+3 by unfold f; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append, List.reverse_cons, List.append_assoc, List.singleton_append, frame]
    rfl

private theorem reverse (x a : Bits) :
    execute frameCode (5*x.length + 3*a.length + 4) ⟨0,x,a,[]⟩ =
      some (frame (x.reverse ++ a),5*x.length + 3*a.length + 4) := by
  induction x generalizing a with
  | nil =>
    have he : execute frameCode (3*a.length + 3 + 1) ⟨0,[],a,[]⟩ =
        tick (execute frameCode (3*a.length+3) ⟨3,[],a,[]⟩) := rfl
    simp only [List.length_nil, mul_zero, zero_add]
    rw [he, output]
    rfl
  | cons b x ih =>
    let f := 5*x.length+3*(b::a).length+4
    have he : execute frameCode (f+2) ⟨0,b::x,a,[]⟩ =
        tick (tick (execute frameCode f ⟨0,x,b::a,[]⟩)) := by cases b <;> rfl
    rw [show 5*(b::x).length + 3*a.length + 4 = f+2 by unfold f; simp only [List.length_cons]; omega, he]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

theorem framed (x : Bits) :
    run frameCode x (5 * x.length + 4) = some (frame x.reverse,5 * x.length + 4) := by
  simpa only [run,List.length_nil,List.append_nil,mul_zero,add_zero] using reverse x []

private theorem compare_bits (x y : Bits) :
    ∃ t, execute code (2*x.length+4) ⟨4,y,x,[]⟩ = some ([decide (x = y)], t) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨4,rfl⟩
    | cons b y => cases b <;> exact ⟨4,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+4 = 2*x.length+4+2 by omega]
    cases y with
    | nil => cases b <;> exact ⟨4,rfl⟩
    | cons c y =>
      by_cases h : b = c
      · subst c
        obtain ⟨t,ht⟩ := ih y
        have he : execute code (2*x.length+4+2) ⟨4,b::y,b::x,[]⟩ =
            tick (tick (execute code (2*x.length+4) ⟨4,y,x,[]⟩)) := by cases b <;> rfl
        refine ⟨t+2,?_⟩
        rw [he,ht]
        simp [tick]
      · cases b <;> cases c <;> first | contradiction | exact ⟨4,rfl⟩

private theorem load (xs ys stack out : Bits) (f k : ℕ)
    (h : execute code f ⟨4, ys, xs.reverse ++ stack, []⟩ = some (out, k)) :
    execute code (f+1+3*xs.length) ⟨0,frame xs ++ ys,stack,[]⟩ =
      some (out,k+1+3*xs.length) := by
  induction xs generalizing stack with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at h
    simp only [List.length_nil,mul_zero,Nat.add_zero]
    change tick (execute code f ⟨4,ys,stack,[]⟩) = _
    rw [h]
    rfl
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    have ht := ih (b :: stack) h
    rw [List.length_cons,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]
    have he : execute code (f+1+3*xs.length+3) ⟨0,frame (b::xs) ++ ys,stack,[]⟩ =
        tick (tick (tick (execute code (f+1+3*xs.length) ⟨0,frame xs ++ ys,b::stack,[]⟩))) := by
      cases b <;> rfl
    rw [he,ht]
    rfl

theorem linear (x y : Bits) :
    ∃ t, check x y = some (decide (x = y), t) ∧ t ≤ 10 * x.length + 9 := by
  obtain ⟨k,hk⟩ := compare_bits x y
  have hb := (cost_bounds hk).2.1
  have hr := load x.reverse y [] _ _ k (by simpa using hk)
  rw [List.length_reverse,show 2*x.length+4+1+3*x.length = 5*x.length+5 by omega] at hr
  unfold check run
  have hf := framed x
  unfold run at hf
  simp only [hf,Option.bind_eq_bind,Option.bind_some,hr]
  exact ⟨_,rfl,by omega⟩

theorem execution (x y : Bits) :
    ∃ t, check x y = some (decide (x = y), t) ∧ t ≤ 30 * (x.length + y.length) + 30 := by
  obtain ⟨t,ht,hb⟩ := linear x y
  exact ⟨t,ht,by omega⟩

end FlatnessBits.InputEquality
