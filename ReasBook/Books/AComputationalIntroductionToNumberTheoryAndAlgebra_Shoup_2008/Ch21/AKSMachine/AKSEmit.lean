/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore

@[expose] public section
namespace AKS.IntProgram
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

def emitVerdict (v : Bool) : Program :=
  [assign (imm 1) 0,assign (imm 0) 1,assign (imm 1) 2,
    assign (imm (if v then 1 else 0)) 3,.halt]

theorem emitVerdict_run (P : Program) (entry B : ℕ) (v : Bool) (m : Memory)
    (loc : Placed P entry (emitVerdict v))
    (one : 1 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+4,out⟩ 4 B ∧
      P.getD (entry+4) .halt=.halt ∧ outputMatches out [if v then 1 else 0] := by
  let a := Function.update m 0 1
  let b := Function.update a 1 0
  let c := Function.update b 2 1
  let out := Function.update c 3 (if v then 1 else 0)
  have ra : BoundedPath P ⟨entry,m⟩ ⟨entry+1,a⟩ 1 B :=
    assign_path (loc 0 (by simp [emitVerdict])) rfl safe (by simpa using one)
  have rb : BoundedPath P ⟨entry+1,a⟩ ⟨entry+2,b⟩ 1 B :=
    assign_path (loc 1 (by simp [emitVerdict])) rfl (boundedPath_final ra) (by simp)
  have rc : BoundedPath P ⟨entry+2,b⟩ ⟨entry+3,c⟩ 1 B :=
    assign_path (loc 2 (by simp [emitVerdict])) rfl (boundedPath_final rb) (by simpa using one)
  have rd : BoundedPath P ⟨entry+3,c⟩ ⟨entry+4,out⟩ 1 B :=
    assign_path (loc 3 (by simp [emitVerdict])) rfl (boundedPath_final rc) (by cases v <;> simp [one])
  refine ⟨out,boundedPath_trans ra (boundedPath_trans rb (boundedPath_trans rc rd)),
    loc 4 (by simp [emitVerdict]),?_⟩
  cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
  all_goals
    intro i hi
    have four : (serialize [(0:ℤ)]).length = 4 := by decide
    have iLt : i<4 := four ▸ hi
    interval_cases i <;> simp [out,c,b,a] <;> rfl

end AKS.IntProgram
