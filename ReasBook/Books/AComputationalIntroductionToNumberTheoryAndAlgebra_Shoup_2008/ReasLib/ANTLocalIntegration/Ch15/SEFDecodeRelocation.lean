/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFDecodeSafety
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFDecodeSafety
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety SEFUnaryDecode

def shifted (pc:ℕ) (s:State):State:=⟨pc+s.pc,s.memory⟩

theorem step_lift (P:Program) (pc:ℕ) (loc:Placed P pc (decodeCode pc))
    (s z:State) (exec:step (decodeCode 0) s=some z):
    step P (shifted pc s)=some (shifted pc z):=by
  rcases s with ⟨i,m⟩
  have small:i<12:=by
    by_contra! h
    have miss:(decodeCode 0).getD i .halt=.halt:=by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (decodeCode 0).length ≤ i by change 12 ≤ i;omega)]
    simp only [step,miss]at exec;cases exec
  have fetch:P.getD (pc+i) .halt=(decodeCode pc).getD i .halt:=loc i small
  simp only [shifted,step,fetch]
  simp only [step]at exec
  interval_cases i
  all_goals norm_num [decodeCode,doubleCode,assign,reg,imm,dst,jump] at exec ⊢
  all_goals simp only [IntRAM.read,arithmetic,address,comparison]at exec ⊢
  all_goals try simp only [Option.bind_some]at exec ⊢
  all_goals try split at exec
  all_goals try cases exec
  all_goals simp_all [shifted,Nat.add_assoc]

theorem run_lift (P:Program) (pc:ℕ) (loc:Placed P pc (decodeCode pc))
    (s z:State) (t:ℕ) (exec:run (decodeCode 0) s t=some z):
    run P (shifted pc s) t=some (shifted pc z):=by
  induction t generalizing z with
  | zero => simpa only [run,Option.some.injEq]using congrArg (shifted pc) (Option.some.inj exec)
  | succ t ih =>
    rw [run]at exec ⊢
    cases prev:run (decodeCode 0) s t with
    | none => simp [prev]at exec
    | some u =>
      simp only [prev,Option.bind_some]at exec
      rw [ih u prev]
      exact step_lift P pc loc u z exec

private theorem run_before {P:Program} {s z:State} {t k:ℕ}
    (h:run P s (t+k)=some z):∃u,run P s t=some u:=by
  induction k generalizing z with
  | zero => exact ⟨z,h⟩
  | succ k ih =>
    rw [Nat.add_succ,run]at h
    cases prev:run P s (t+k) with
    | none => simp [prev]at h
    | some u => exact ih prev

theorem prefix_lift_bound (P:Program) (pc base M:ℕ) (original:Memory)
    (loc:Placed P pc (decodeCode pc)) (s z:State) (T:ℕ)
    (above:259 ≤ base) (positive:0<M) (source:StoreBound M original)
    (good:Good base M original s) (safe:StoreBound M s.memory)
    (done:run (decodeCode 0) s T=some z):
    run P (shifted pc s) T=some (shifted pc z) ∧
    ∀j ≤ T,∀u,run P (shifted pc s) j=some u→StoreBound (M*(j+1)) u.memory:=by
  refine ⟨run_lift P pc loc s z T done,?_⟩
  intro j hj u actual
  obtain ⟨v,past⟩:=run_before (P:=decodeCode 0) (s:=s) (z:=z) (t:=j) (k:=T-j)
    (by simpa only [Nat.add_sub_of_le hj]using done)
  have eq:shifted pc v=u:=Option.some.inj ((run_lift P pc loc s v j past).symm.trans actual)
  subst u
  exact (prefix_bound base M original s v j above positive source good safe past).2
end ANTLocal.Ch15.SEFDecodeSafety
end
