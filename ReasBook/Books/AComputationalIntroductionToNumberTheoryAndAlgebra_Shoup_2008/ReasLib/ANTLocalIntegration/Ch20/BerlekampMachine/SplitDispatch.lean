/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SplitTest

@[expose] public section
namespace ANTLocal.Ch20.B2Machine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine (controlTape controls_on_run ddf_fetch)
open ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.EDFMachine hiding Program State Instr
open ANTLocal.Ch20.Berlekamp (splitter)

def splitTestFuel (e q : ℕ) : ℕ :=
  14+(if q%2=0 then traceLoopFuel e (Nat.size q-1)+1 else oddTestFuel e q)

attribute [local irreducible] run

set_option maxHeartbeats 2400000 in
theorem splitTest_correct {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (t entry ret e : ℕ) (g beta : F[X])
    (ep : 0 < e) (gm : g.Monic) (gd : g.natDegree=e) (small : beta.natDegree < e)
    (fetch : ∀ j < 254, code[entry+j]?=(splitTestCode entry ret)[j]?)
    (ready : SplitTestStart (run code input t) entry e (Fintype.card F) g beta) :
    let q := Fintype.card F
    SplitTestResult (run code input t) (run code input (t+splitTestFuel e q)) ret e q g
      (((splitter F).comp beta)%ₘg) := by
  let q := Fintype.card F
  let s := run code input t
  let a := controlTape commonSetup
  let b : Program := [.branchNatEq 137 130 (entry+14) (entry+77)]
  let c := scalarTraceCode (entry+14) ret
  let d := oddTestCode (entry+77) ret
  have that : ∀ j < (a++b++c++d).length, code[entry+j]?=(a++b++c++d)[j]? := by
    change ∀ j < (splitTestCode entry ret).length, _
    rwa [splitTestCode_length]
  have fa : ∀ j < 13, code[entry+j]?=a[j]? := by
    simpa only [List.nil_append,List.length_nil,Nat.add_zero,List.append_assoc,show a.length=13 from rfl] using
      ddf_fetch code [] a (b++c++d) entry (by simpa only [List.nil_append,List.append_assoc] using that)
  have fb : code[entry+13]?=some (.branchNatEq 137 130 (entry+14) (entry+77)) := by
    have pick : ∀ j < 1, code[entry+13+j]?=b[j]? := by
      simpa only [List.append_assoc,show a.length=13 from rfl,show b.length=1 from rfl] using
        ddf_fetch code a b (c++d) entry (by simpa only [List.append_assoc] using that)
    simpa only [Nat.add_zero,b,List.getElem?_cons_zero] using pick 0 (by decide)
  have fc : ∀ j < 63, code[entry+14+j]?=c[j]? := by
    simpa only [show (a++b).length=14 from rfl,show c.length=63 from scalarTraceCode_length _ _] using
      ddf_fetch code (a++b) c d entry that
  have fd : ∀ j < 177, code[entry+77+j]?=d[j]? := by
    have abc : (a++b++c).length=77 := by
      rw [List.length_append,show (a++b).length=14 from rfl,show c.length=63 from scalarTraceCode_length _ _]
    simpa only [abc,show d.length=177 from oddTestCode_length _ _,List.append_nil] using
      ddf_fetch code (a++b++c) d [] entry (by simpa only [List.append_nil] using that)
  let t1 := t+13
  let t2 := t1+1
  let x := run code input t1
  let z := run code input t2
  have setup : x=afterControls s commonSetup :=
    controls_on_run code input t entry commonSetup fa ready.pc ready.live
  have xpc : x.pc=entry+13 := (congrArg State.pc setup).trans
    ((afterControls_frame s commonSetup).1.trans (by rw [ready.pc];rfl))
  have xlive : x.status=.running := (congrArg State.status setup).trans
    ((afterControls_frame s commonSetup).2.1.trans ready.live)
  have xf : x.fields=s.fields := (congrArg State.fields setup).trans (afterControls_frame s commonSetup).2.2.1
  have xo : x.fieldOps=s.fieldOps := (congrArg State.fieldOps setup).trans (afterControls_frame s commonSetup).2.2.2.1
  have xs : x.fieldSpace=s.fieldSpace :=
    (congrArg State.fieldSpace setup).trans (afterControls_frame s commonSetup).2.2.2.2
  have xn (j : ℕ) (hj : 132 ≤ j) : x.naturals j=s.naturals j := by
    rw [setup]
    apply afterControls_preserves
    simp [commonSetup,bankAssignment,assignmentDestination]
    omega
  have r120 : s.naturals 120=e := ready.eReg
  have r136 : s.naturals 136=Nat.size q-1 := ready.logReg
  have px : TracePorts x e := by
    constructor <;> rw [setup] <;>
      simp [afterControls,commonSetup,bankAssignment,Assignment.apply,nextNat,r120,Nat.mul_comm]
  have count : x.naturals 131=Nat.size q-1 := by
    rw [setup]
    simp [afterControls,commonSetup,bankAssignment,Assignment.apply,nextNat,r136]
  have ptest : x.naturals 137=q%2 := (xn _ (by decide)).trans ready.parityReg
  let dest := if q%2=0 then entry+14 else entry+77
  have branch : z={x with pc:=dest} := by
    change run code input (t1+1)=_
    rw [run]
    change step code x = _
    simp [step,xpc,xlive,fb,ptest,px.zero,dest]
  have atDest : SplitTestReady z dest e q g beta := by
    rw [branch]
    refine ⟨rfl,xlive,?_,count,(xn _ (by decide)).trans ready.qReg,?_,?_,?_⟩
    · exact ⟨px.width,px.sample,px.square,px.trace,px.one,px.temp,px.zero⟩
    · intro j hj
      exact (congrFun xf j).trans (ready.modulus _ hj)
    · intro j hj
      exact (congrFun xf _).trans (ready.base _ hj)
    · intro j hlo hhi
      exact (congrFun xf _).trans (ready.zero _ hlo hhi)
  suffices certified :
      SplitTestResult z (run code input (t+splitTestFuel e q)) ret e q g (((splitter F).comp beta)%ₘg) by
    obtain ⟨pc,live,ports,modulus,out,cost,space,regs,frame⟩ := certified
    refine ⟨pc,live,ports,modulus,out,?_,?_,?_,?_⟩
    · rw [branch,xo] at cost
      exact cost
    · rw [branch,xs] at space
      exact space
    · intro j hj
      exact (regs _ hj).trans (show z.naturals j=s.naturals j by rw [branch]; exact xn _ hj)
    · intro j hj
      exact (frame _ hj).trans (show z.fields j=s.fields j by rw [branch]; exact congrFun xf j)
  by_cases even : ringChar F=2
  · have bit : q%2=0 := (characteristicTwo_log even).2
    have destEq : dest=entry+14 := by simp [dest,bit]
    rw [destEq] at atDest
    have cert := scalarTrace_correct code input t2 (entry+14) ret e g beta even ep gm gd small fc atDest
    have ft : t+splitTestFuel e q=t2+traceLoopFuel e (Nat.size q-1)+1 := by
      dsimp [splitTestFuel,t2,t1]
      rw [if_pos bit]
      omega
    rwa [ft]
  · have bit : q%2=1 := FiniteField.odd_card_of_char_ne_two even
    have odd : q%2 ≠ 0 := by rw [bit]; decide
    have destEq : dest=entry+77 := by simp [dest,odd]
    rw [destEq] at atDest
    have cert := oddTest_correct code input t2 (entry+77) ret e g beta even ep gm gd small fd atDest
    have ft : t+splitTestFuel e q=t2+oddTestFuel e q := by
      dsimp [splitTestFuel,t2,t1]
      rw [if_neg odd]
      omega
    rwa [ft]

end ANTLocal.Ch20.B2Machine
end
