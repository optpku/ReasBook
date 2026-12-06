/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ComposeBanks
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

abbrev BankPair := ℕ × ℕ

def bankPlanCode : ℕ → List BankPair → Program
  | _, [] => []
  | e, (a,b)::ps => bankCopyCode e a b ++ bankPlanCode (e+9) ps

def copiedCells {F : Type*} (src dst d : ℕ) (cells : ℕ → F) (i : ℕ) : F :=
  if dst ≤ i ∧ i < dst+d then cells (src+(i-dst)) else cells i

def copiedPlan {F : Type*} (r : ℕ → ℕ) (d : ℕ) : List BankPair → (ℕ → F) → (ℕ → F)
  | [], cells => cells
  | (a,b)::ps,cells => copiedPlan r d ps (copiedCells (r a) (r b) d cells)

def bankPlanLimit (r : ℕ → ℕ) (d : ℕ) : List BankPair → ℕ
  | [] => 0
  | (a,b)::ps => max (max (r a+d) (r b+d)) (bankPlanLimit r d ps)

abbrev PreservedBankReg (i : ℕ) : Prop := i≠moveSrc ∧ i≠moveDst ∧ i≠moveCount

def ValidBankPlan (r : ℕ → ℕ) (d : ℕ) (ps : List BankPair) : Prop :=
  ∀ ab ∈ ps, PreservedBankReg ab.1 ∧ PreservedBankReg ab.2 ∧
    (r ab.1+d ≤ r ab.2 ∨ r ab.2+d ≤ r ab.1)

/-- Execute a fixed sequence of row moves. The closed address map can be reused
throughout the whole sequence and the full field memory is specified extensionally. -/
theorem bank_plan_run {F : Type*} [Field F] (P : Program) (e d : ℕ) (r : ℕ → ℕ)
    (ps : List BankPair) (s : State F) (loc : Placed P e (bankPlanCode e ps))
    (pc : s.pc=e) (live : s.status=.running)
    (atS : ∀ i, PreservedBankReg i → s.naturals i=r i)
    (width : r 17=d) (zero : r ctlZero=0) (one : r ctlOne=1) (ok : ValidBankPlan r d ps) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+9*ps.length ∧ z.status=.running ∧
      (∀ i, PreservedBankReg i → z.naturals i=s.naturals i) ∧
      z.fields=copiedPlan r d ps s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (bankPlanLimit r d ps) := by
  induction ps generalizing e s with
  | nil => exact ⟨0,s,.nil s,pc,live,fun _ _ => rfl,rfl,rfl,le_max_left ..⟩
  | cons ab ps ih =>
    rcases ab with ⟨a,b⟩
    obtain ⟨first,last⟩ := placed_append loc
    obtain ⟨sa,sb,apart⟩ := ok (a,b) (by simp)
    obtain ⟨v,path,here,go,nv,bank,far,fee,space⟩ := bank_copy P e a b (r a) (r b) d s first pc live
      (atS _ sa) (atS _ sb) sb.1 ((atS _ (by decide)).trans width)
      ((atS _ (by decide)).trans zero) ((atS _ (by decide)).trans one) apart
    have reg (i) (good : PreservedBankReg i) := nv i good.1 good.2.1 good.2.2
    obtain ⟨ticks,z,rest,exit,liveZ,nz,fieldsZ,feeZ,spaceZ⟩ := ih (e+9) v last here go
      (fun i hi => (reg i hi).trans (atS i hi)) (fun ab mem => ok ab (List.mem_cons_of_mem _ mem))
    have eq : v.fields=copiedCells (r a) (r b) d s.fields := by
      funext i
      unfold copiedCells
      split_ifs with h
      · obtain ⟨hi,lo⟩ := h
        have add : r b + (i-r b)=i := by omega
        simpa only [add] using bank (i-r b) (by omega)
      · exact far i (by omega)
    refine ⟨_,z,path.trans rest,?_,liveZ,fun i hi => (nz i hi).trans (reg i hi),?_,
      feeZ.trans fee,?_⟩
    · rw [exit,List.length_cons,Nat.mul_succ]; omega
    · rw [fieldsZ,eq]; rfl
    · exact spaceZ.trans (by simp only [bankPlanLimit]; omega)

end ANTLocal.Ch20.FastFactor
end
