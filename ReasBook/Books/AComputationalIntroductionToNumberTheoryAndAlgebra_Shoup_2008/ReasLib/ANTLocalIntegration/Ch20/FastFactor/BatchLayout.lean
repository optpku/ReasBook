/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.PreparedDdf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.RelocateRows
import Mathlib.Tactic

/-! Natural control ports translating the modular-composition producer's
final table layout into the DDF reader's low workspace. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM EDFMachine DdfMachine

def batchPortSetup : List NatCommand :=
  [.constant 62 0,.constant 63 1,.add 60 17 62,.add 64 721 63,.add 72 60 63,
   .constant 90 13,.mul 82 90 60,.constant 90 11,.add 82 82 90,.mul 93 721 721,
   .mul 95 721 60,.add 95 722 95,.mul 96 64 93,.add 96 95 96,.add 97 95 93,
   .add 98 721 62,.mul 83 98 72,.add 83 82 83,.add 99 83 63,.add 90 83 62,
   .constant 91 0,.add 92 72 62]

def batchGiantSetup : List NatCommand := [.add 90 82 62,.add 91 96 62,.add 94 98 62]
def batchBabySetup : List NatCommand := [.add 90 83 72,.add 91 97 62,.add 94 98 62]

structure BatchPorts {F : Type*} (s : ANTLocal.Computation.FieldRAM.State F) (lay : TableLayout) (h p : ℕ) : Prop where
  deg : s.naturals 60=lay.degree
  zero : s.naturals 62=0
  block : s.naturals 64=lay.m
  row : s.naturals 72=lay.n
  dstG : s.naturals 82=lay.A
  dstB : s.naturals 83=lay.B
  width : s.naturals 92=lay.n
  stride : s.naturals 93=h*h
  srcG : s.naturals 96=p+lay.m*(h*h)
  srcB : s.naturals 97=p+h*h
  count : s.naturals 98=h
  pivot : s.naturals 99=lay.B+1

theorem BatchPorts.transfer {F : Type*} {s z : ANTLocal.Computation.FieldRAM.State F} {lay : TableLayout} {h p : ℕ}
    (b : BatchPorts s lay h p) (zero : z.naturals 62=0)
    (frame : ∀ i, i=60 ∨ i=64 ∨ i=72 ∨ i=82 ∨ i=83 ∨ i=92 ∨ i=93 ∨ i=96 ∨ i=97 ∨ i=98 ∨ i=99 → z.naturals i=s.naturals i) :
    BatchPorts z lay h p := ⟨(frame 60 (by decide)).trans b.deg,zero,(frame 64 (by decide)).trans b.block,
      (frame 72 (by decide)).trans b.row,(frame 82 (by decide)).trans b.dstG,(frame 83 (by decide)).trans b.dstB,
      (frame 92 (by decide)).trans b.width,(frame 93 (by decide)).trans b.stride,(frame 96 (by decide)).trans b.srcG,
      (frame 97 (by decide)).trans b.srcB,(frame 98 (by decide)).trans b.count,(frame 99 (by decide)).trans b.pivot⟩

attribute [local irreducible] run

/-- Read degree, table pointer and block width from the terminal Horner
state in registers 17, 722 and 721. Compute all intermediate addresses. -/
theorem batch_ports_run {F : Type*} [Ring F] (P : ANTLocal.Computation.FieldRAM.Program) (x : Input F)
    (t e src h : ℕ) (lay : TableLayout) (m : lay.m=h+1)
    (site : ∀ j < 22, P[e+j]?=(batchPortSetup.map NatCommand.emit)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (d : (run P x t).naturals 17=lay.degree) (b : (run P x t).naturals 721=h) (p : (run P x t).naturals 722=src) :
    let s := run P x t
    let z := run P x (t+22)
    BatchPorts z lay h (src+h*lay.degree) ∧ z.pc=e+22 ∧ z.status=.running ∧
    z.naturals 90=lay.B ∧ z.naturals 91=0 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have go := table_controls_run P x batchPortSetup t e site pc live
  change run P x (t+22)=_ at go
  dsimp only;rw [go]
  have layout : lay.A=13*lay.degree+11 := by dsimp [TableLayout.A,factorFieldBase];omega
  have locB : lay.B=lay.A+h*lay.n := by simp [TableLayout.B,m]
  have n : lay.n=lay.degree+1 := rfl
  obtain ⟨atPC,ok,mem,ops,space⟩ := controlledState_frame batchPortSetup (run P x t)
  refine ⟨?_,atPC.trans (by rw [pc];rfl),ok.trans live,?_,?_,mem,ops,space⟩
  · constructor <;> simp [controlState,batchPortSetup,NatCommand.apply,NatCommand.effect,d,b,p,locB,layout,n,m]
  · simp [controlState,batchPortSetup,NatCommand.apply,NatCommand.effect,d,b,locB,layout,n]
  · rfl

end ANTLocal.Ch20.FastFactor
