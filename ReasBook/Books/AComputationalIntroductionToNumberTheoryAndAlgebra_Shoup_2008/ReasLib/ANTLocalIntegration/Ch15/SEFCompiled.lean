/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFExtraction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFFinalProgram
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFMachine
open ANTLocal
open AKS.IntProgram (Placed placed_append)
open SEFCollection SEFProduct
open SEFProposal (Located splitLocated)

def suffix (pc:ℕ):IntRAM.Program:=exitTape pc++finalCode (pc+637)
def executable (entry:IntRAM.Program):RandomIntRAM.Program:=
  entry.map .deterministic ++ (collector entry.length ++ (suffix (done entry.length)).map .deterministic)

theorem both_size (pc:ℕ):(bothTape pc).length=592:=by
  have prime:(primeFoldTape (pc+399)).length=193:=by unfold primeFoldTape;simp only [List.length_append,prime_size,List.length_cons,List.length_nil]
  have init:(RandomIntRAM.deterministicCode (productSetup.emit pc)).length=8:=rfl
  unfold bothTape;simp only [List.length_append,init,left_size,scalar_size,prime]
theorem exit_size (pc:ℕ):(exitTape pc).length=637:=by
  have base:(RandomIntRAM.deterministicCode (extractSupport.emit pc)).length=45:=rfl
  unfold exitTape;simp only [List.length_append,base,both_size]

theorem no_external (entry:IntRAM.Program):RandomIntRAM.NoOracle (executable entry):=by
  intro key start len out
  have mid:=SEFCollection.noOracle entry.length key start len out
  simpa [executable] using mid

theorem embed {P:RandomIntRAM.Program} {pc:ℕ} {xs:IntRAM.Program} (loc:Located P pc (xs.map .deterministic)):
    Placed (RandomIntRAM.deterministicCode P) pc xs:=by
  intro i hi
  have hit : P.getD (pc+i) (.deterministic .halt)=.deterministic (xs.getD i .halt):=by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using loc i (by simpa)
  simp only [List.getD_eq_getElem?_getD,RandomIntRAM.deterministicCode,List.getElem?_map] at hit ⊢
  cases q:P[pc+i]? with
  | none=>simp [q] at hit ⊢;exact hit
  | some a=>simp only [q,Option.getD_some] at hit;subst a;simp

structure Wiring (P:RandomIntRAM.Program) (e:ℕ) (entry:IntRAM.Program):Prop where
  no:RandomIntRAM.NoOracle P
  input:Placed (RandomIntRAM.deterministicCode P) 0 entry
  collect:Installed P e
  extract:Placed (RandomIntRAM.deterministicCode P) (done e) (exitTape (done e))
  finish:Placed (RandomIntRAM.deterministicCode P) (done e+637) (finalCode (done e+637))

theorem wire (entry:IntRAM.Program):Wiring (executable entry) entry.length entry:=by
  let P:=executable entry
  have self:Located P 0 (executable entry):=by intro i hi;simp [P]
  obtain ⟨head,tail⟩:=splitLocated (xs:=entry.map .deterministic) self
  simp only [List.length_map,Nat.zero_add] at tail
  obtain ⟨loop,stop⟩:=splitLocated (xs:=collector entry.length) tail
  rw [collector_length] at stop
  have all:Placed (RandomIntRAM.deterministicCode P) (done entry.length) (suffix (done entry.length)):=embed stop
  obtain ⟨leave,final⟩:=placed_append (xs:=exitTape (done entry.length)) all
  rw [exit_size] at final
  exact ⟨no_external entry,embed head,installed loop,leave,final⟩

theorem real_halt_after (entry:IntRAM.Program) (pc:ℕ) (lower:done entry.length ≤ pc)
    (stopped:(RandomIntRAM.deterministicCode (executable entry)).getD pc .halt=.halt):
    (executable entry).getD pc (.deterministic .halt)=.deterministic .halt:=by
  let pre:=entry.map RandomIntRAM.Instr.deterministic++collector entry.length
  have n:pre.length=done entry.length:=by simp [pre,done,collector_length]
  have big:pre.length ≤ pc:=by omega
  have unfoldP:executable entry=pre++(suffix (done entry.length)).map .deterministic:=by simp [executable,pre,List.append_assoc]
  rw [unfoldP] at stopped ⊢
  simp only [List.getD_eq_getElem?_getD,RandomIntRAM.deterministicCode,List.getElem?_map,List.getElem?_append_right big] at stopped ⊢
  cases idx:(suffix (done entry.length))[pc-pre.length]? with
  | none=>simp [idx]
  | some op=>simp [idx] at stopped ⊢;exact stopped
end ANTLocal.Ch15.SEFMachine
