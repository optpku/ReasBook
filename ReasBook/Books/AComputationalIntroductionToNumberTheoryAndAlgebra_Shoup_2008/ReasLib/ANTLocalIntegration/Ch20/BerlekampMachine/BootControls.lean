/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Data.Nat.Log

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def halvingStep : List NatCommand :=
  [.div halvingReg halvingReg B2Machine.twoReg,.add binaryWidthReg binaryWidthReg ctlOne]

def halvingCode (entry : ℕ) : Program :=
  [det (.branchNatLt halvingReg B2Machine.twoReg (entry+4) (entry+1))] ++
    (controlCode halvingStep ++ [det (.jump entry)])

structure LogAt {F : Type*} (s : State F) (entry value acc : ℕ) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  input : s.naturals halvingReg=value
  width : s.naturals binaryWidthReg=acc
  one : s.naturals ctlOne=1
  two : s.naturals B2Machine.twoReg=2

def LogFrame {F : Type*} (s z : State F) : Prop :=
  (∀ i, i ≠ halvingReg → i ≠ binaryWidthReg → z.naturals i=s.naturals i) ∧
    z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace

theorem log_loop_run {F : Type*} [Field F] (P : Program) (entry value acc : ℕ) (s : State F)
    (loc : Placed P entry (halvingCode entry)) (atLoop : LogAt s entry value acc) :
    ∃ z, DetPath P s z (4*Nat.log 2 value+1) ∧ z.pc=entry+4 ∧ z.status=.running ∧
      z.naturals binaryWidthReg=acc+Nat.log 2 value ∧ LogFrame s z := by
  have gate : P[entry]?=some (det (.branchNatLt halvingReg B2Machine.twoReg (entry+4) (entry+1))) := by
    have h := loc 0 (by change 0<4; decide)
    change P[entry+0]?=some _ at h
    simpa only [Nat.add_zero] using h
  obtain ⟨_,rest⟩ := placed_append loc
  obtain ⟨body,tail⟩ := placed_append rest
  have back : P[entry+3]?=some (det (.jump entry)) := by
    have h : Placed P (entry+3) [det (.jump entry)] := tail
    simpa using h 0 (by simp)
  induction value using Nat.strong_induction_on generalizing s acc with
  | h value ih =>
    by_cases small : value < 2
    · let z : State F := {s with pc:=entry+4}
      have path : DetPath P s z 1 := by
        simpa only [atLoop.input,atLoop.two,if_pos small] using
          lt_branch_run P s gate atLoop.pc atLoop.live
      have logZero : Nat.log 2 value=0 := Nat.log_of_lt small
      exact ⟨z,by simpa only [logZero,Nat.mul_zero,Nat.zero_add] using path,rfl,atLoop.live,
        by simpa only [logZero,Nat.add_zero] using atLoop.width,fun _ _ _ => rfl,rfl,rfl,rfl⟩
    let a : State F := {s with pc:=entry+1}
    let b := controlState halvingStep a
    let next : State F := {b with pc:=entry}
    have enter : DetPath P s a 1 := by
      simpa only [atLoop.input,atLoop.two,if_neg small] using
        lt_branch_run P s gate atLoop.pc atLoop.live
    have run : DetPath P a b 2 := control_run P _ _ _ body rfl atLoop.live
    have backPC : b.pc=entry+3 := by change (entry+1)+1+1=entry+3; omega
    have loop : DetPath P b next 1 := jump_run P b back backPC atLoop.live
    have valueNext : LogAt next entry (value/2) (acc+1) := by
      refine ⟨rfl,atLoop.live,?_,?_,?_,?_⟩ <;>
        simp [next,b,a,controlState,halvingStep,NatCommand.apply,NatCommand.effect,
          atLoop.input,atLoop.width,atLoop.one,atLoop.two]
    have smaller : value/2 < value := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨z,path,pc,live,width,keeps,field,spent,space⟩ := ih (value/2) smaller (acc+1) next valueNext
    have logLarge : 0 < Nat.log 2 value := Nat.log_pos (by decide) (by omega)
    have size : Nat.log 2 (value/2)+1=Nat.log 2 value := by rw [Nat.log_div_base]; omega
    refine ⟨z,?_,pc,live,?_,?_,field,spent,space⟩
    · have eq : 1+2+1+(4*Nat.log 2 (value/2)+1)=4*Nat.log 2 value+1 := by omega
      exact eq ▸ ((enter.trans run).trans loop).trans path
    · rw [width]; omega
    · intro i h₁ h₂
      rw [keeps _ h₁ h₂]
      simp [next,b,a,controlState,halvingStep,NatCommand.apply,NatCommand.effect,
        Function.update_of_ne,h₁,h₂]

def bootControls : List NatCommand :=
  [.copy strideReg degreeWidthReg,.copy commonReg basisCountReg,.copy cardReg fieldCardReg,
    .constant poolReg 128,.mul poolReg poolReg strideReg,.constant totalReg 1,
    .constant doneReg 0,.constant sizesReg 10000,.constant binaryWidthReg 0,
    .copy halvingReg fieldCardReg,.constant B2Machine.twoReg 2,.div parityReg fieldCardReg B2Machine.twoReg,
    .mul parityReg parityReg B2Machine.twoReg,.sub parityReg fieldCardReg parityReg]

def bootControlCode (entry : ℕ) : Program :=
  controlCode bootControls ++ halvingCode (entry+14)

theorem bootControlCode_length (entry : ℕ) : (bootControlCode entry).length=18 := rfl

theorem boot_control_registers {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (entry : ℕ) (s : State F) (f : F[X]) (g : Fin r → F[X])
    (loc : Placed P entry (bootControlCode entry)) (pc : s.pc=entry) (live : s.status=.running)
    (basis : BasisStored f g s) :
    ∃ z, DetPath P s z (14+(4*Nat.log 2 (Fintype.card F)+1)) ∧
      z.pc=entry+18 ∧ z.status=.running ∧
      AgendaControls z (f.natDegree+1) r (Fintype.card F) 0 1 ∧ BasisStored f g z ∧
      z.naturals binaryWidthReg=Nat.log 2 (Fintype.card F) ∧ z.naturals parityReg=Fintype.card F%2 ∧
      (∀ j : ℕ, 360 ≤ j → z.naturals j = s.naturals j) ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨pre,loop⟩ := placed_append loc
  let a := controlState bootControls s
  have ran : DetPath P s a 14 := control_run P entry _ _ pre pc live
  have logAt : LogAt a (entry+14) (Fintype.card F) 0 := by
    refine ⟨?_,live,?_,?_,?_,?_⟩ <;>
      simp [a,controlState,bootControls,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        pc,basis.fieldCard,basis.zero,basis.one,Nat.add_assoc]
  obtain ⟨z,halved,zPc,zLive,zWidth,nats,fields,spent',space'⟩ :=
    log_loop_run P (entry+14) _ _ a loop logAt
  have ranAll := ran.trans halved
  have base (i : ℕ) (safe : i≥360 ∨ i∈([degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,
          inputSpanReg,sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne] : List ℕ)) :
      z.naturals i=s.naturals i := by
    have guards : i≠halvingReg ∧ i≠binaryWidthReg := by
      rcases safe with high|low
      · dsimp only [halvingReg,binaryWidthReg]; omega
      · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
          sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at low
        dsimp only [halvingReg,binaryWidthReg]; omega
    rw [nats _ guards.1 guards.2]
    rcases safe with high|low
    · simp (disch:=omega) [a,controlState,bootControls,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,binaryWidthReg,halvingReg,
        B2Machine.twoReg,parityReg]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at low
      rcases low with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl
  have original : AgendaControls a (f.natDegree+1) r (Fintype.card F) 0 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [a,controlState,bootControls,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        basis.width,basis.count,basis.fieldCard,basis.one,basis.zero]
  have regs : AgendaControls z (f.natDegree+1) r (Fintype.card F) 0 1 := by
    apply original.transport
    intro i hi
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hi
    apply nats i <;> (dsimp only [halvingReg,binaryWidthReg];omega)
  have val : z.naturals parityReg=Fintype.card F%2 := by
    rw [nats _ (by decide) (by decide)]
    simp [a,controlState,bootControls,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      basis.fieldCard,basis.zero]
    have term := Nat.mod_add_div (Fintype.card F) 2
    omega
  refine ⟨z,ranAll,by simpa [Nat.add_assoc] using zPc,zLive,regs,?_,by simpa using zWidth,val,
    fun i hi => base i (.inl hi),fields,spent',space'⟩
  apply basis.frame
  · intro i hi
    rcases hi with lo|high
    · exact base i (.inr lo)
    · exact base i (.inl (by dsimp only [archivedWidthBase] at high;omega))
  · intro i _
    exact congrFun fields i

theorem boot_control_run {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (entry : ℕ) (s : State F) (f : F[X]) (g : Fin r → F[X])
    (loc : Placed P entry (bootControlCode entry)) (pc : s.pc=entry) (live : s.status=.running)
    (basis : BasisStored f g s) (pool : FactorPool s (f.natDegree+1) [f])
    (gap : GapZero s (f.natDegree+1)) (mem : FiniteMemory s) (space : s.fieldSpace ≤ maxSpace f.natDegree) :
    ∃ z, DetPath P s z (14+(4*Nat.log 2 (Fintype.card F)+1)) ∧
      z.fieldOps=s.fieldOps ∧ LiveAt f g z (entry+18) 0 [f] := by
  obtain ⟨z,path,atEnd,alive,controls,stored,width,parity,high,fields,ops,sp⟩ :=
    boot_control_registers P entry s f g loc pc live basis
  refine ⟨z,path,ops,⟨atEnd,alive,controls,stored,?_,?_,width,parity,
    finite_after path mem,sp.trans_le space⟩⟩
  · intro i hi
    exact (pool i hi).frame (high _ (by dsimp only [widthAddress];omega)) (fun _ _ => congrFun fields _)
  · intro i lo hi
    exact (congrFun fields i).trans (gap i lo hi)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
