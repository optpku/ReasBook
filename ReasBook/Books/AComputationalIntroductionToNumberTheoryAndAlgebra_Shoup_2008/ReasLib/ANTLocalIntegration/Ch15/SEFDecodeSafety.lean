/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFUnaryDecode
import Mathlib.Tactic
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
@[expose] public section
namespace ANTLocal.Ch15.SEFDecodeSafety
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open SEFUnaryDecode

def Good (base M:ℕ) (original:Memory) (s:State):Prop:=
  0 ≤ s.memory remaining ∧
  (s.pc≠0 ∧ s.pc ≤ 8 → 0<s.memory remaining) ∧
  s.memory pointer=(base:ℤ)+s.memory remaining-(if s.pc=8 then 1 else 0) ∧
  (s.memory bit).natAbs ≤ M ∧
  ∀j,226 ≤ j→s.memory j=original j

private theorem updated {m:Memory} {B C:ℕ} (h:StoreBound B m) (grow:B ≤ C) (i:ℕ) (v:ℤ)
    (hv:v.natAbs ≤ C):StoreBound C (Function.update m i v):=by
  intro j;by_cases same:j=i
  · subst j;simpa using hv
  · exact (Function.update_of_ne same ..) ▸ (h j).trans grow

/-- Every actual decoder instruction preserves its input window and
increases the scalar register bound by at most the initial input bound. -/
theorem step_safe (base M C:ℕ) (original:Memory) (s z:State)
    (above:259 ≤ base) (positive:0<M) (mc:M ≤ C) (source:StoreBound M original)
    (good:Good base M original s) (safe:StoreBound C s.memory)
    (exec:step (decodeCode 0) s=some z):
    Good base M original z ∧ StoreBound (C+M) z.memory:=by
  rcases s with ⟨pc,m⟩
  have small:pc<12:=by
    by_contra! h
    have miss:(decodeCode 0).getD pc .halt=.halt:=by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (decodeCode 0).length ≤ pc by change 12 ≤ pc;omega)]
    simp only [step,miss]at exec;cases exec
  rcases good with ⟨nonneg,pos,ptr,bitBound,frame⟩
  interval_cases pc
  all_goals
    simp only [step]at exec
    norm_num [decodeCode,doubleCode,AKS.IntProgram.assign,AKS.IntProgram.reg,AKS.IntProgram.imm,AKS.IntProgram.dst,AKS.IntProgram.jump,
      value,limit,counter,pointer,remaining,bit]at exec
  all_goals try (simp only [IntRAM.read,arithmetic,address,comparison]at exec)
  all_goals try (simp only [Option.bind_some]at exec)
  all_goals try (split at exec)
  all_goals try (cases exec)
  all_goals dsimp only [value,limit,counter,pointer,remaining,bit] at nonneg pos ptr bitBound frame safe
  all_goals norm_num at pos ptr
  all_goals simp only [decide_eq_true_eq,not_true_eq_false] at *
  all_goals
    have fetched:(m (m 223).toNat).natAbs ≤ M:=by
      rw [frame _ (by omega)]
      exact source _
  all_goals constructor
  all_goals try dsimp only [Good]
  all_goals try simp (disch:=omega) [Function.update_apply,value,limit,counter,pointer,remaining,bit, nonneg, pos, ptr, bitBound, frame]
  all_goals try omega
  all_goals try exact fun j=>(safe j).trans (by omega)
  all_goals try apply updated safe (by omega)
  all_goals try simp only [add_zero,Int.natAbs_zero]
  all_goals try omega
  all_goals try exact (safe _).trans (by omega)
  all_goals try exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (safe _) bitBound)
  all_goals try exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (safe _) (by simpa using positive))
  all_goals try exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (safe _) (by simpa using positive))
  all_goals repeat' apply And.intro
  all_goals try exact frame
  all_goals try exact source _
  all_goals try exact (source _).trans (by omega)
  all_goals try (intro j hj; rw [if_neg (by omega)]; exact frame j hj)
  all_goals
    have v:=safe 220
    have c:=safe 222
    have p:=safe 223
    have r:=safe 224
    have av:=Int.natAbs_add_le (m 220) 1
    have ac:=Int.natAbs_add_le (m 222) 1
    have ar:=Int.natAbs_sub_le (m 224) 1
    have ap:=Int.natAbs_sub_le ((base:ℤ)+m 224) 1
    simp only [Int.natAbs_one] at av ac ar ap
    try rw [ptr] at p
    try omega

/-- Pointwise store control uses elapsed instructions, not the decoded
parameter as an unearned initial bound. -/
theorem prefix_bound (base M:ℕ) (original:Memory) (s z:State) (t:ℕ)
    (above:259 ≤ base) (positive:0<M) (source:StoreBound M original)
    (good:Good base M original s) (safe:StoreBound M s.memory)
    (exec:run (decodeCode 0) s t=some z):
    Good base M original z ∧ StoreBound (M*(t+1)) z.memory:=by
  induction t generalizing z with
  | zero =>
    have eq:s=z:=by simpa only [run,Option.some.injEq]using exec
    subst z
    simpa using And.intro good safe
  | succ t ih =>
    rw [run]at exec
    cases prev:run (decodeCode 0) s t with
    | none => simp [prev]at exec
    | some u =>
      simp only [prev,Option.bind_some]at exec
      obtain ⟨gu,su⟩:=ih u prev
      have grow:M ≤ M*(t+1):=by nlinarith
      have next:=step_safe base M (M*(t+1)) original u z above positive grow source gu su exec
      convert next using 1 <;> congr 1 <;> ring
end ANTLocal.Ch15.SEFDecodeSafety
end
