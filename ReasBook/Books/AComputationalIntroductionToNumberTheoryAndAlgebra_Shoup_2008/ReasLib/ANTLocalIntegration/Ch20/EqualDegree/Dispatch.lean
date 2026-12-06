/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Prepare

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

private theorem dispatch_sites {P : Program} {entry finish run : ℕ}
    (loc : Placed P entry (dispatchCode entry finish run)) :
    P[entry]?=some (det (.branchNatEq doneReg totalReg finish (entry+1))) ∧
    Placed P (entry+1) (controlCode chooseSlot) ∧
    P[entry+6]?=some (det (.branchNatEq currentWidthReg widthLimitReg (entry+7) run)) ∧
    P[entry+7]?=some (det (.natAdd doneReg doneReg ctlOne)) ∧
    P[entry+8]?=some (det (.jump entry)) := by
  have h0 := loc 0 (by change 0<9; decide)
  have h6 := loc 6 (by change 6<9; decide)
  have h7 := loc 7 (by change 7<9; decide)
  have h8 := loc 8 (by change 8<9; decide)
  change P[entry+0]?=some (det (.branchNatEq doneReg totalReg finish (entry+1))) at h0
  rw [dispatchCode,List.append_assoc] at loc
  obtain ⟨_,rest⟩ := placed_append loc
  obtain ⟨setup,_⟩ := placed_append rest
  exact ⟨by simpa only [Nat.add_zero] using h0,setup,h6,h7,h8⟩

theorem dispatch_finish {F : Type*} [Field F] (P : Program) (entry finish run : ℕ)
    (s : State F) (loc : Placed P entry (dispatchCode entry finish run))
    (pc : s.pc=entry) (live : s.status=.running)
    (allDone : s.naturals doneReg=s.naturals totalReg) :
    DetPath P s {s with pc:=finish} 1 := by
  obtain ⟨fetch,_,_,_,_⟩ := dispatch_sites loc
  apply DetPath.one (by simpa [pc] using fetch)
  simp [FieldRAM.step,pc,live,det_fetch fetch,allDone]

def chosenState {F : Type*} (s : State F) (entry : ℕ) : State F :=
  controlState chooseSlot {s with pc:=entry+1}

theorem dispatch_pick {F : Type*} [Field F] (P : Program) (entry finish run W k q done total : ℕ)
    (s : State F) (g : F[X]) (loc : Placed P entry (dispatchCode entry finish run))
    (pc : s.pc=entry) (live : s.status=.running) (work : done<total)
    (regs : AgendaControls s W k q done total) (slot : FactorSlot s W done g) :
    let z := chosenState s entry
    DetPath P s z 6 ∧ z.pc=entry+6 ∧ z.status=.running ∧
      SlotControls z W done g.natDegree ∧ z.naturals widthLimitReg=k+1 ∧
      (∀ r, r≠temporaryIndexReg → r≠currentWidthReg → r≠currentAddrReg → r≠widthLimitReg →
        z.naturals r=s.naturals r) ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨gate,load,_,_,_⟩ := dispatch_sites loc
  let chosen : State F := {s with pc:=entry+1}
  let z := controlState chooseSlot chosen
  have unequal : done≠total := by omega
  have once : DetPath P s chosen 1 := by
    apply DetPath.one (by simpa [pc] using gate)
    simp [FieldRAM.step,pc,live,det_fetch gate,regs.done,regs.total,unequal,chosen]
  have body : DetPath P chosen z 5 := control_run P _ _ _ load rfl live
  refine ⟨once.trans body,rfl,live,⟨?_,?_⟩,?_,?_,rfl,rfl,rfl⟩
  · simp [chosenState,z,chosen,controlState,chooseSlot,NatCommand.apply,NatCommand.effect,
      regs.done,regs.pool,regs.stride]
  · simp [chosenState,z,chosen,controlState,chooseSlot,NatCommand.apply,NatCommand.effect,
      regs.sizes,regs.done,slot.width,
      Function.update_of_ne (by change 10000+done≠210; omega : 10000+done≠temporaryIndexReg)]
  · simp [chosenState,z,chosen,controlState,chooseSlot,NatCommand.apply,NatCommand.effect,regs.common,regs.one]
  · intro r a b c d
    exact chosen_frame chosen r ⟨a,b,c,d⟩

theorem dispatch_split {F : Type*} [Field F] (P : Program) (entry finish run : ℕ)
    (s : State F) (loc : Placed P entry (dispatchCode entry finish run))
    (pc : s.pc=entry+6) (live : s.status=.running)
    (size : s.naturals currentWidthReg≠s.naturals widthLimitReg) :
    DetPath P s {s with pc:=run} 1 := by
  obtain ⟨_,_,test,_,_⟩ := dispatch_sites loc
  apply DetPath.one (by simpa [pc] using test)
  simp [FieldRAM.step,pc,live,det_fetch test,size]

def leafState {F : Type*} (s : State F) (entry : ℕ) : State F :=
  {s with pc:=entry,naturals:=Function.update s.naturals doneReg (s.naturals doneReg+1)}

theorem dispatch_leaf {F : Type*} [Field F] (P : Program) (entry finish run : ℕ)
    (s : State F) (loc : Placed P entry (dispatchCode entry finish run))
    (pc : s.pc=entry+6) (live : s.status=.running)
    (size : s.naturals currentWidthReg=s.naturals widthLimitReg) (one : s.naturals ctlOne=1) :
    DetPath P s (leafState s entry) 3 := by
  obtain ⟨_,_,test,add,back⟩ := dispatch_sites loc
  let chosen : State F := {s with pc:=entry+7}
  let next := FieldRAM.nextNat chosen doneReg (s.naturals doneReg+1)
  have check : DetPath P s chosen 1 := by
    apply DetPath.one (by simpa [pc] using test)
    simp [FieldRAM.step,pc,live,det_fetch test,size,chosen]
  have increase : DetPath P chosen next 1 := by
    apply DetPath.one add
    simp [FieldRAM.step,chosen,live,det_fetch add,one,next]
  have back' : DetPath P next (leafState s entry) 1 := by
    apply DetPath.one back
    simp [FieldRAM.step,FieldRAM.nextNat,chosen,live,det_fetch back,next,leafState]
  exact check.trans (increase.trans back')

theorem chosen_keeps_controls {F : Type*} {s z : State F} {W k q done total : ℕ}
    (ready : AgendaControls s W k q done total)
    (frame : ∀ r, r≠temporaryIndexReg → r≠currentWidthReg → r≠currentAddrReg → r≠widthLimitReg →
      z.naturals r=s.naturals r) :
    AgendaControls z W k q done total := by
  apply ready.transport
  intro r hr
  simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
    List.mem_cons,List.not_mem_nil,or_false] at hr
  apply frame r <;> (dsimp only [temporaryIndexReg,currentWidthReg,currentAddrReg,widthLimitReg]; omega)

theorem chosen_keeps_meta {F : Type*} {s z : State F}
    (frame : ∀ r, r≠temporaryIndexReg → r≠currentWidthReg → r≠currentAddrReg → r≠widthLimitReg →
      z.naturals r=s.naturals r) (i : ℕ) :
    z.naturals (widthAddress i)=s.naturals (widthAddress i) := by
  apply frame <;> (dsimp only [temporaryIndexReg,currentWidthReg,currentAddrReg,widthLimitReg,widthAddress]; omega)


end ANTLocal.Ch20.EDFMachine
end
