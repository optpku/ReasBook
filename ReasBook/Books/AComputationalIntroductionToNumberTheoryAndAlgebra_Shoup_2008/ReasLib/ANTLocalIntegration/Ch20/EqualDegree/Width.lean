/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Boot

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation

abbrev binaryWidthReg := 207
abbrev halfArgumentReg := 262
abbrev twoReg := 263

def widthPrep : List NatCommand :=
  [.constant twoReg 2, .constant binaryWidthReg 0, .copy halfArgumentReg cardReg]

def widthStep : List NatCommand :=
  [.div halfArgumentReg halfArgumentReg twoReg, .add binaryWidthReg binaryWidthReg ctlOne]

def widthLoop (entry : ℕ) : Program :=
  [det (.branchNatLt halfArgumentReg twoReg (entry+4) (entry+1))] ++
    controlCode widthStep ++ [det (.jump entry)]

def widthCode (entry : ℕ) : Program :=
  controlCode widthPrep ++ widthLoop (entry+3)

theorem widthCode_length (entry : ℕ) : (widthCode entry).length=7 := rfl

def widthFrame {F : Type*} (s z : State F) : Prop :=
  (∀ i, i≠binaryWidthReg → i≠halfArgumentReg → i≠twoReg → z.naturals i=s.naturals i) ∧
    z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace

theorem widthFrame.trans {F : Type*} {s t z : State F}
    (t₁ : widthFrame s t) (t₂ : widthFrame t z) : widthFrame s z :=
  ⟨fun i a b c => (t₂.1 i a b c).trans (t₁.1 i a b c),t₂.2.1.trans t₁.2.1,
    t₂.2.2.1.trans t₁.2.2.1,t₂.2.2.2.trans t₁.2.2.2⟩

structure WidthAt {F : Type*} (s : State F) (entry n acc : ℕ) : Prop where
  pc : s.pc=entry
  running : s.status=.running
  remainingPower : s.naturals halfArgumentReg=2^n
  counter : s.naturals binaryWidthReg=acc
  one : s.naturals ctlOne=1
  two : s.naturals twoReg=2

private theorem width_loop_run {F : Type*} [Field F] (P : Program) (entry n acc : ℕ) (s : State F)
    (loc : Placed P entry (widthLoop entry)) (live : WidthAt s entry n acc) :
    ∃ out, DetPath P s out (4*n+1) ∧ WidthAt out (entry+4) 0 (acc+n) ∧ widthFrame s out := by
  have gate : P[entry]?=some (det (.branchNatLt halfArgumentReg twoReg (entry+4) (entry+1))) := by
    simpa only [Nat.add_zero,widthLoop,List.append_assoc,List.cons_append,List.nil_append,List.getElem?_cons_zero] using loc 0 (by change 0<4; decide)
  rw [widthLoop,List.append_assoc] at loc
  obtain ⟨_,rest⟩ := placed_append loc
  obtain ⟨body,back⟩ := placed_append rest
  have jump : P[entry+3]?=some (det (.jump entry)) := by
    have site : Placed P (entry+3) [det (.jump entry)] := back
    simpa using site 0 (by simp)
  induction n generalizing acc s with
  | zero =>
    let out : State F := {s with pc:=entry+4}
    have once : DetPath P s out 1 := by
      apply DetPath.one (by simpa [live.pc] using gate)
      simp [FieldRAM.step,live.running,live.pc,det_fetch gate,live.remainingPower,live.two,out]
    exact ⟨out,once,⟨rfl,live.running,live.remainingPower,live.counter,live.one,live.two⟩,
      fun _ _ _ _ => rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    let begin : State F := {s with pc:=entry+1}
    let middle := controlState widthStep begin
    let next : State F := {middle with pc:=entry}
    have power : 0<2^n := by positivity
    have enough : ¬2^(n+1)<(2:ℕ) := by rw [pow_succ]; omega
    have once : DetPath P s begin 1 := by
      apply DetPath.one (by simpa [live.pc] using gate)
      simp [FieldRAM.step,live.running,live.pc,det_fetch gate,live.remainingPower,live.two,enough,begin]
    have compute : DetPath P begin middle 2 := control_run P _ _ _ body rfl live.running
    have backPC : middle.pc=entry+3 := by
      change (entry+1)+1+1=entry+3
      omega
    have backRan : DetPath P middle next 1 := by
      apply DetPath.one (by simpa [backPC] using jump)
      have state : middle.status=s.status := rfl
      simp [FieldRAM.step,state,live.running,backPC,det_fetch jump,next]
    have after : WidthAt next entry n (acc+1) := by
      refine ⟨rfl,live.running,?_,?_,?_,?_⟩ <;>
        simp [next,middle,begin,controlState,widthStep,NatCommand.apply,NatCommand.effect,
          live.remainingPower,live.counter,live.one,live.two,pow_succ]
    have stay : widthFrame s next := by
      exact ⟨fun i a b _ => by simp [next,middle,begin,controlState,widthStep,NatCommand.apply,
        NatCommand.effect,Function.update_of_ne,a,b],rfl,rfl,rfl⟩
    obtain ⟨out,work,outAt,outFrame⟩ := ih (acc+1) next after
    refine ⟨out,?_,?_,stay.trans outFrame⟩
    · exact (show 4+(4*n+1)=4*(n+1)+1 by omega) ▸ (once.trans (compute.trans backRan)).trans work
    · simpa only [Nat.add_right_comm acc 1 n,Nat.add_assoc] using outAt

theorem width_run {F : Type*} [Field F] (P : Program) (entry w : ℕ) (s : State F)
    (loc : Placed P entry (widthCode entry)) (pc : s.pc=entry) (run : s.status=.running)
    (q : s.naturals cardReg=2^w) (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1) :
    ∃ out, DetPath P s out (3+(4*w+1)) ∧ WidthAt out (entry+7) 0 w ∧ widthFrame s out := by
  let ready := controlState widthPrep s
  unfold widthCode at loc
  obtain ⟨pre,loop⟩ := placed_append loc
  have prep : DetPath P s ready 3 := control_run P _ _ _ pre pc run
  have live : WidthAt ready (entry+3) w 0 := by
    refine ⟨?_,run,?_,?_,?_,?_⟩ <;>
      simp [ready,controlState,widthPrep,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        q,zero,one,pc,Nat.add_assoc]
  have frame : widthFrame s ready := by
    exact ⟨fun i a b c => by simp [ready,controlState,widthPrep,NatCommand.apply,
      NatCommand.copy,NatCommand.effect,Function.update_of_ne,a,b,c],rfl,rfl,rfl⟩
  obtain ⟨out,work,done,kept⟩ := width_loop_run P (entry+3) w 0 ready loop live
  exact ⟨out,prep.trans work,by simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.zero_add] using done,frame.trans kept⟩

end ANTLocal.Ch20.EDFMachine
end
