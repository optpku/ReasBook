/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesPack
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusBatch
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

def packStartPorts : List NatCommand :=
  [.constant 6 0, .constant 7 1, .copy 5 17, .mul 8 hornerWidth hornerWidth,
   .mul 4 hornerWidth 17, .add 4 4 hornerTable, .sub 22 hornerCoeffs 4, .div 22 22 8,
   .add 4 4 8, .constant 23 64, .add 23 23 22, .constant 12 2, .add 12 12 23,
   .copy 11 22, .constant 1 0]

def packStartCode : Program :=
  [det (.fieldMove scalarTempReg scalarTempReg)] ++ controlCode packStartPorts

/-- Establish the input bounds for in-place serialization by touching the last cell.
Saving the directory base and the output count above register 20 protects them during packing. -/
theorem pack_start_run {F : Type*} [Field F] (P : Program) (e src p temp h n : ℕ)
    (f giant : F[X]) (s : State F) (loc : Placed P e packStartCode)
    (st : HornerAt s e src (p+n*(h*h)) temp h h f giant 0)
    (pdef : p=src+h*f.natDegree) (positive : 0<h*h) :
    ∃ z, DetPath P s z 16 ∧ PackAt z (e+16) (p+h*h) 0 f.natDegree (h*h) (n+64+2) n ∧
      z.naturals 22=n ∧ z.naturals 23=n+64 ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace (temp+1) := by
  obtain ⟨a,ports⟩ := placed_append loc
  have fetch : P[e]?=some (det (.fieldMove scalarTempReg scalarTempReg)) := a 0 (by simp)
  let u := FieldRAM.nextField s temp (s.fields temp) [temp] 0
  have touch : DetPath P s u 1 := by
    apply DetPath.one (by simpa only [st.pc] using fetch)
    simp [FieldRAM.step,st.pc,st.go,det_fetch fetch,st.scratch,u]
  let z := controlState packStartPorts u
  have pU : u.pc=e+1 := by change s.pc+1=e+1; rw [st.pc]
  have ready : DetPath P u z 15 := control_run P _ packStartPorts u ports pU st.go
  have hsub : (p+n*(h*h))-(h*f.natDegree+src)=n*(h*h) := by omega
  have hdiv : n*(h*h)/(h*h)=n := Nat.mul_div_cancel _ positive
  have sh : u.naturals hornerWidth=h := st.width
  have sd : u.naturals 17=f.natDegree := st.ctrl.width
  have ss : u.naturals hornerTable=src := st.source
  have so : u.naturals hornerCoeffs=p+n*(h*h) := st.coeff
  have sz : u.naturals ctlZero=0 := st.zero
  have clean : z.fields=s.fields := by
    change Function.update s.fields temp (s.fields temp) = s.fields
    exact Function.update_eq_self ..
  have z22 : z.naturals 22=n := by
    simp [z,packStartPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      sh,sd,ss,so,sz,hsub,hdiv]
  have z23 : z.naturals 23=n+64 := by
    simp [z,packStartPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      sh,sd,ss,so,sz,hsub,hdiv,Nat.add_comm 64 n]
  refine ⟨z,touch.trans ready,?_,z22,z23,clean,?_,?_⟩
  · have liveU : u.status=.running := st.go
    have cancel : (src+(h*f.natDegree+n*(h*h))-(src+h*f.natDegree))/(h*h)=n := by
      rw [show src+(h*f.natDegree+n*(h*h))-(src+h*f.natDegree)=n*(h*h) by omega,hdiv]
    constructor <;> simp [z,packStartPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      pU,sh,sd,ss,so,sz,hsub,hdiv,Nat.add_assoc,Nat.add_comm 64 n,Nat.add_comm 2 (64+n),
      pdef,Nat.add_comm (h*f.natDegree) src,st.go,liveU,cancel] <;> omega
  · change s.fieldOps+0=s.fieldOps; omega
  · change (FieldRAM.touch s [temp,temp]).fieldSpace=_
    simp [FieldRAM.touch]

end ANTLocal.Ch20.FastFactor
end
