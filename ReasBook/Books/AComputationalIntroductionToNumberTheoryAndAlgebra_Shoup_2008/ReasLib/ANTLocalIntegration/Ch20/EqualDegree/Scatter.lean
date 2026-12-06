/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation
open FieldRAM (Status)

def naturalOutputPrep : List NatCommand :=
  [.constant 0 4,.constant 1 1,.add 2 commonReg 1,.add 3 totalReg totalReg,
    .add 3 3 1,.add 3 3 1]

def naturalPairWrites : List NatCommand :=
  [.store 0 2,.add 0 0 1,.store 0 1,.add 0 0 1]

def naturalOutputTail : List NatCommand :=
  [.sub 0 0 1,.sub 0 0 1,.constant 3 2,.div 1 0 3,.mul 1 1 2,.constant 3 1]

def naturalLoopCode (head : ℕ) : Program :=
  [det (.branchNatLt 0 3 (head+1) (head+6))] ++ controlCode naturalPairWrites ++ [det (.jump head)]

def naturalFinishCode (entry : ℕ) : Program :=
  controlCode naturalOutputPrep ++ naturalLoopCode (entry+6) ++
    controlCode naturalOutputTail ++ [det .halt]

theorem naturalFinishCode_length (pc : ℕ) : (naturalFinishCode pc).length=19 := rfl

structure ScatterAt {F : Type*} (s : State F) (head c k j : ℕ) : Prop where
  pc : s.pc=head
  running : s.status=.running
  ptr : s.naturals 0=2*j+2
  one : s.naturals 1=1
  width : s.naturals 2=k+1
  stop : s.naturals 3=2*c+2
  written : ∀ i, 1 ≤ i → i < j → s.naturals (2*i+2)=k+1 ∧ s.naturals (2*i+3)=1

private theorem natLoop_sites {P : Program} {head : ℕ}
    (loc : Placed P head (naturalLoopCode head)) :
    P[head]?=some (det (.branchNatLt 0 3 (head+1) (head+6))) ∧
    Placed P (head+1) (controlCode naturalPairWrites) ∧
    P[head+5]?=some (det (.jump head)) := by
  have h0 := loc 0 (by change 0<6; decide)
  have h5 := loc 5 (by change 5<6; decide)
  change P[head+0]?=some (det (.branchNatLt 0 3 (head+1) (head+6))) at h0
  rw [naturalLoopCode,List.append_assoc] at loc
  obtain ⟨_,next⟩ := placed_append loc
  obtain ⟨body,_⟩ := placed_append next
  exact ⟨by simpa only [Nat.add_zero] using h0, body, h5⟩

set_option maxHeartbeats 1500000 in
private theorem scatter_cycle {F : Type*} [Field F] (P : Program) (head c k j : ℕ)
    (s : State F) (loc : Placed P head (naturalLoopCode head))
    (inv : ScatterAt s head c k j) (lo : 1 ≤ j) (hi : j < c) :
    ∃ out, DetPath P s out 6 ∧ ScatterAt out head c k (j+1) ∧
      out.fields=s.fields ∧ out.fieldOps=s.fieldOps ∧ out.fieldSpace=s.fieldSpace := by
  obtain ⟨test,body,back⟩ := natLoop_sites loc
  let a : State F := {s with pc:=head+1}
  let mid := controlState naturalPairWrites a
  let out : State F := {mid with pc:=head}
  have take : 2*j+2 < 2*c+2 := by omega
  have enter : DetPath P s a 1 := by
    apply DetPath.one (by simpa [inv.pc] using test)
    simp [FieldRAM.step,det_fetch test,inv.running,inv.pc,inv.ptr,inv.stop,take,a]
  have bodyRan : DetPath P a mid 4 := control_run P _ _ _ body rfl inv.running
  obtain ⟨ip,active,fields,ops,space⟩ := controlledState_frame naturalPairWrites a
  have position : mid.pc=head+5 := by simpa only [mid,a,naturalPairWrites,List.length_cons,List.length_nil,
    Nat.add_assoc,Nat.reduceAdd] using ip
  have jump : DetPath P mid out 1 := by
    apply DetPath.one (by simpa [position] using back)
    have h : mid.status=.running := active.trans inv.running
    simp [FieldRAM.step,position,h,det_fetch back,out]
  have state : mid.naturals =
    Function.update
      (Function.update
        (Function.update
          (Function.update s.naturals (2*j+2) (k+1)) 0 (2*j+3))
        (2*j+3) 1) 0 (2*j+4) := by
    simp (disch := omega) [mid,a,controlState,naturalPairWrites,NatCommand.apply,NatCommand.effect,
      inv.ptr,inv.one,inv.width,Nat.add_assoc]
  refine ⟨out,enter.trans (bodyRan.trans jump),⟨rfl,active.trans inv.running,?_,?_,?_,?_,?_⟩,
    fields,ops,space⟩
  · change mid.naturals 0=2*(j+1)+2
    rw [state,Function.update_self]
    omega
  · change mid.naturals 1=1
    simp (disch := omega) [state,inv.one]
  · change mid.naturals 2=k+1
    simp (disch := omega) [state,inv.width]
  · change mid.naturals 3=2*c+2
    simp (disch := omega) [state,inv.stop]
  · intro i h₁ h₂
    change mid.naturals (2*i+2)=k+1 ∧ mid.naturals (2*i+3)=1
    by_cases same : i=j
    · subst i
      simp (disch := omega) [state]
    · rcases inv.written i h₁ (by omega) with ⟨width,one⟩
      simp (disch := omega) [state,width,one]

private theorem scatter_loop {F : Type*} [Field F] (P : Program) (head c k j remaining : ℕ)
    (s : State F) (loc : Placed P head (naturalLoopCode head))
    (inv : ScatterAt s head c k j) (lo : 1 ≤ j) (hj : j+remaining=c) :
    ∃ out, DetPath P s out (6*remaining+1) ∧ ScatterAt out (head+6) c k c ∧
      out.fields=s.fields ∧ out.fieldOps=s.fieldOps ∧ out.fieldSpace=s.fieldSpace := by
  induction remaining generalizing j s with
  | zero =>
    have same : j=c := by omega
    subst j
    obtain ⟨fetch,_,_⟩ := natLoop_sites loc
    let out : State F := {s with pc:=head+6}
    have once : DetPath P s out 1 := by
      apply DetPath.one (by simpa [inv.pc] using fetch)
      simp [FieldRAM.step,inv.running,inv.pc,det_fetch fetch,inv.ptr,inv.stop,out]
    exact ⟨out,once,⟨rfl,inv.running,inv.ptr,inv.one,inv.width,inv.stop,inv.written⟩,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨mid,ran,atNext,mem,ops,space⟩ := scatter_cycle P head c k j s loc inv lo (by omega)
    obtain ⟨out,ran',done,mem',ops',space'⟩ := ih (j+1) mid atNext (by omega) (by omega)
    refine ⟨out,?_,done,mem'.trans mem,ops'.trans ops,space'.trans space⟩
    exact (show 6+(6*n+1)=6*(n+1)+1 by omega) ▸ ran.trans ran'

structure WrittenHeaders {F : Type*} (s : State F) (c k : ℕ) : Prop where
  status : s.status=.done
  naturalLength : s.naturals 0=2*c
  fieldLength : s.naturals 1=c*(k+1)
  width : ∀ i < c, s.naturals (2*i+2)=k+1
  multiplicity : ∀ i < c, s.naturals (2*i+3)=1

set_option maxHeartbeats 1500000 in
theorem natural_finish_run {F : Type*} [Field F] (P : Program) (entry W k q c : ℕ)
    (s : State F) (loc : Placed P entry (naturalFinishCode entry))
    (here : s.pc=entry) (live : s.status=.running) (positive : 0 < c)
    (reg : AgendaControls s W k q c c) :
    ∃ out, DetPath P s out (6+ (6*(c-1)+1)+6+1) ∧ WrittenHeaders out c k ∧
      out.fields=s.fields ∧ out.fieldOps=s.fieldOps ∧ out.fieldSpace=max s.fieldSpace (c*(k+1)) := by
  simp only [naturalFinishCode,List.append_assoc] at loc
  obtain ⟨prep,rest⟩ := placed_append loc
  obtain ⟨loop,rest⟩ := placed_append rest
  obtain ⟨tail,stop⟩ := placed_append rest
  let ready := controlState naturalOutputPrep s
  have start : DetPath P s ready 6 := control_run P _ _ _ prep here live
  obtain ⟨pc,act,values,ops,space⟩ := controlledState_frame naturalOutputPrep s
  have inv : ScatterAt ready (entry+6) c k 1 := by
    refine ⟨by simpa [ready,here,naturalOutputPrep] using pc,act.trans live,?_,?_,?_,?_,?_⟩
    · simp [ready,controlState,naturalOutputPrep,NatCommand.apply,NatCommand.effect]
    · simp [ready,controlState,naturalOutputPrep,NatCommand.apply,NatCommand.effect]
    · simp [ready,controlState,naturalOutputPrep,NatCommand.apply,NatCommand.effect,reg.common]
    · simp (disch := omega) [ready,controlState,naturalOutputPrep,NatCommand.apply,NatCommand.effect,
         reg.total,Nat.two_mul,Nat.add_assoc,commonReg,totalReg]
    · intro i lo hi
      omega
  obtain ⟨mid,ran,complete,frame,cost,used⟩ :=
    scatter_loop P (entry+6) c k 1 (c-1) ready loop inv (by omega) (by omega)
  let finish := controlState naturalOutputTail mid
  have last : DetPath P mid finish 6 := control_run P _ _ _ tail complete.pc complete.running
  obtain ⟨endPC,endLive,endFields,endOps,endSpace⟩ := controlledState_frame naturalOutputTail mid
  have haltPC : finish.pc=entry+18 := by
    rw [endPC,complete.pc]
    rfl
  have haltFetch : P[finish.pc]?=some (det .halt) := by
    rw [haltPC]
    have site : Placed P (entry+18) [det .halt] := stop
    simpa using site 0 (by simp)
  have count : finish.naturals 0=2*c := by
    simp [finish,controlState,naturalOutputTail,NatCommand.apply,NatCommand.effect,
      complete.ptr,complete.one]
  have storedWidth : finish.naturals 2=k+1 := by
    simp [finish,controlState,naturalOutputTail,NatCommand.apply,NatCommand.effect,complete.width]
  have area : finish.naturals 1=c*(k+1) := by
    have half : (2*c+2-1-1)/2=c := by omega
    simp [finish,controlState,naturalOutputTail,NatCommand.apply,NatCommand.effect,
      complete.ptr,complete.one,complete.width,half]
  let out : State F := {finish with status:=.done, fieldSpace:=max finish.fieldSpace (c*(k+1))}
  have finishRan : DetPath P finish out 1 := by
    apply DetPath.one haltFetch
    have finalLive : finish.status=.running := endLive.trans complete.running
    simp [FieldRAM.step,finalLive,det_fetch haltFetch,area,out]
  refine ⟨out,(start.trans ran).trans (last.trans finishRan),⟨rfl,count,area,?_,?_⟩,
    endFields.trans (frame.trans values),endOps.trans (cost.trans ops),?_⟩
  · intro i hi
    by_cases hz : i=0
    · simpa [out,hz] using storedWidth
    · change finish.naturals (2*i+2)=k+1
      simpa (disch:=omega) [finish,controlState,naturalOutputTail,NatCommand.apply,
        NatCommand.effect] using (complete.written i (by omega) hi).1
  · intro i hi
    by_cases hz : i=0
    · subst i
      simp [out,finish,controlState,naturalOutputTail,NatCommand.apply,NatCommand.effect]
    · change finish.naturals (2*i+3)=1
      simpa (disch:=omega) [finish,controlState,naturalOutputTail,NatCommand.apply,
        NatCommand.effect] using (complete.written i (by omega) hi).2
  · change max finish.fieldSpace (c*(k+1))=_
    rw [endSpace,used,space]

end ANTLocal.Ch20.EDFMachine
end
