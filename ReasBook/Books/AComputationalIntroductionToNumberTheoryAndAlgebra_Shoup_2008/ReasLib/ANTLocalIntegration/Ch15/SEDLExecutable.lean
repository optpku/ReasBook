/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRuntime
import Mathlib.Tactic

/-! A single finite executable joins the physical entry prefix, random
collector and deterministic result suffix. All loops target fixed addresses. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal
open ANTLocal.RandomIntRAM (deterministicCode NoOracle)
open AKS.IntProgram (Placed)
open SEFProposal (Located splitLocated)
open SEDLSampler

def donePC (pc : ℕ) := pc+1844

set_option maxRecDepth 8192 in
theorem cycle_size (pc last : ℕ) : (cycle pc last gammaJob alphaJob unitJob).length=1844 := by
  unfold cycle coldStage stage
  simp only [List.length_append,List.length_map,trialTape_length]
  rfl

def executable (entry : IntRAM.Program) : RandomIntRAM.Program :=
  entry.map .deterministic ++ (cycle entry.length (donePC entry.length) gammaJob alphaJob unitJob ++
    (finishTape (donePC entry.length)).map .deterministic)

structure Wiring (P : RandomIntRAM.Program) (entry : IntRAM.Program) : Prop where
  no : NoOracle P
  input : Placed (deterministicCode P) 0 entry
  sites : CycleSites P entry.length (donePC entry.length) gammaJob alphaJob unitJob
  exit : Placed (deterministicCode P) (donePC entry.length) (finishTape (donePC entry.length))
  halt : ∀j, donePC entry.length≤j → (deterministicCode P).getD j .halt=.halt →
    P.getD j (.deterministic .halt)=.deterministic .halt

theorem wiring (entry : IntRAM.Program) : Wiring (executable entry) entry := by
  let P:=executable entry
  let mid:=cycle entry.length (donePC entry.length) gammaJob alphaJob unitJob
  let pre:=entry.map RandomIntRAM.Instr.deterministic++mid
  have self : Located P 0 (executable entry) := by intro j hj;simp [P]
  obtain ⟨_,tail⟩ := splitLocated (xs:=entry.map .deterministic) self
  simp only [List.length_map,Nat.zero_add] at tail
  obtain ⟨loop,_⟩ := splitLocated (xs:=mid) tail
  have len : mid.length=1844 := cycle_size ..
  have proj : deterministicCode P=entry++(deterministicCode mid++finishTape (donePC entry.length)) := by
    simp [P,executable,mid,deterministicCode,List.map_map,Function.comp_def]
  have all : Placed (deterministicCode P) 0 (entry++(deterministicCode mid++finishTape (donePC entry.length))) := by
    rw [proj];intro i hi;simp
  obtain ⟨first,rest⟩ := AKS.IntProgram.placed_append (xs:=entry) all
  obtain ⟨_,finish⟩ := AKS.IntProgram.placed_append (xs:=deterministicCode mid) rest
  have count : (deterministicCode mid).length=1844 := by simpa [deterministicCode] using len
  simp only [Nat.zero_add,count] at finish
  refine ⟨?_,first,cycle_sites loop,finish,?_⟩
  · intro key start count out
    have h := no_oracle_cycle entry.length (donePC entry.length) gammaJob alphaJob unitJob key start count out
    simpa [executable] using h
  · intro j above stopped
    have big : pre.length≤j := by simpa only [pre,List.length_append,List.length_map,len,donePC] using above
    have eq : executable entry=pre++(finishTape (donePC entry.length)).map .deterministic := by simp [executable,pre,mid,List.append_assoc]
    rw [eq] at stopped ⊢
    simp only [List.getD_eq_getElem?_getD,deterministicCode,List.getElem?_map,List.getElem?_append_right big] at stopped ⊢
    cases idx:(finishTape (donePC entry.length))[j-pre.length]? with
    | none=>simp
    | some op=>simp [idx] at stopped ⊢;exact stopped

end ANTLocal.Ch15.SEDLRowPack
