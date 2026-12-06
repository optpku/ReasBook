/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Reduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FactorFamily
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
namespace ANTLocal.Ch20.B2Machine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine (controlTape controls_on_run ddf_fetch)
open ANTLocal.Ch20.Proposal.RIP
open ANTLocal.Ch20.EDFMachine hiding Program State Instr
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.FrobeniusMachine.PowerControl
open ANTLocal.Ch20.Berlekamp (splitter)

variable {F : Type*} [Field F]

def bankAssignment (reg scale : ℕ) : List Assignment :=
  [.const reg scale,.mul reg reg 120,.add reg reg 124]

def commonSetup : List Assignment :=
  [.const 130 0,.const 124 1,.add 121 120 124] ++ bankAssignment 122 4 ++
    bankAssignment 123 3 ++ bankAssignment 129 6 ++ [.add 131 136 130]

def oddSetup : List Assignment :=
  [.const 128 2,.add 17 120 130,.add 18 123 130,.add 21 121 130,.add 23 122 130] ++
    bankAssignment 19 5 ++ bankAssignment 20 9 ++ bankAssignment 22 2 ++ bankAssignment 24 7

def oddTestCode (entry ret : ℕ) : Program :=
  controlTape oddSetup ++ [.natDiv 14 135 128,.fieldConst 22 1,.fieldConst 18 1] ++
    highestMaskCode (entry+20) ++ modularPowerCode (entry+28) ++ [.fieldSub 18 18 22,.jump ret]

theorem oddTestCode_length (entry ret : ℕ) : (oddTestCode entry ret).length = 177 := by
  simp [oddTestCode,show (controlTape oddSetup).length=17 from rfl,highestMaskCode,modularPowerCode_length]

def scalarTraceCode (entry ret : ℕ) : Program :=
  traceLoopCode entry ++ [.jump ret]

theorem scalarTraceCode_length (entry ret : ℕ) : (scalarTraceCode entry ret).length = 63 := by
  simp [scalarTraceCode,traceLoopCode_length]

def splitTestCode (entry ret : ℕ) : Program :=
  controlTape commonSetup ++ [.branchNatEq 137 130 (entry+14) (entry+77)] ++
    scalarTraceCode (entry+14) ret ++ oddTestCode (entry+77) ret

theorem splitTestCode_length (entry ret : ℕ) : (splitTestCode entry ret).length = 254 := by
  simp [splitTestCode, show (controlTape commonSetup).length=13 from rfl,
    scalarTraceCode_length,oddTestCode_length]

/-- Physical output shared by both parity branches. -/
structure SplitTestResult (s z : State F) (ret e q : ℕ) (g test : F[X]) : Prop where
  pc : z.pc=ret
  live : z.status=.running
  ports : TracePorts z e
  modulus : ∀ i < e+1, z.fields i=g.coeff i
  result : ∀ i < e, z.fields (3*e+1+i)=test.coeff i
  charge : z.fieldOps ≤ s.fieldOps+9*e^2*Nat.size q
  space : z.fieldSpace ≤ max s.fieldSpace (9*e+3)
  nats : ∀ r, 132 ≤ r → z.naturals r=s.naturals r
  frame : ∀ i, 9*e+3 ≤ i → z.fields i=s.fields i

structure SplitTestStart (s : State F) (entry e q : ℕ) (g beta : F[X]) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  eReg : s.naturals 120=e
  qReg : s.naturals 135=q
  logReg : s.naturals 136=Nat.size q-1
  parityReg : s.naturals 137=q%2
  modulus : ∀ i < e+1, s.fields i=g.coeff i
  base : ∀ i < e, s.fields (e+1+i)=beta.coeff i
  zero : ∀ i, 2*e+1 ≤ i → i < 9*e+3 → s.fields i=0

structure SplitTestReady (s : State F) (entry e q : ℕ) (g beta : F[X]) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  ports : TracePorts s e
  traceCount : s.naturals 131=Nat.size q-1
  qReg : s.naturals 135=q
  modulus : ∀ i < e+1, s.fields i=g.coeff i
  base : ∀ i < e, s.fields (e+1+i)=beta.coeff i
  zero : ∀ i, 2*e+1 ≤ i → i < 9*e+3 → s.fields i=0

theorem characteristicTwo_log {F : Type*} [Field F] [Fintype F] (h : ringChar F=2) :
    Nat.log 2 (Fintype.card F)=Nat.size (Fintype.card F)-1 ∧ Fintype.card F % 2 = 0 := by
  obtain ⟨wpos,card⟩ := ANTLocal.Ch20.EqualDegreeOutput.characteristicTwo_width h
  have eq : Nat.log 2 (Fintype.card F)=Nat.size (Fintype.card F)-1 := by
    conv_lhs => rw [card]
    exact Nat.log_pow (by decide) _
  refine ⟨eq,?_⟩
  let w := Nat.size (Fintype.card F)-1
  have hp : w=w-1+1 := by change 0<w at wpos; omega
  calc
    Fintype.card F % 2 = (2^w)%2 := congrArg (fun n : ℕ => n%2) card
    _ = 0 := by conv_lhs => rw [hp,pow_succ]; exact Nat.mul_mod_left _ _

theorem traceResidue_eq_splitter {F : Type*} [Field F] [Fintype F] (ch : ringChar F=2)
    (g beta : F[X]) (gm : g.Monic) (gp : 0 < g.natDegree) (bd : beta.natDegree < g.natDegree) :
    traceResidue g beta (Nat.size (Fintype.card F)-1) = ((splitter F).comp beta)%ₘg := by
  have hs : splitter F=binaryTracePolynomial (F:=F) (Nat.size (Fintype.card F)-1) 1 := by
    simp [splitter,ch,(characteristicTwo_log ch).1]
  let raw := (splitter F).comp beta
  let trace := traceResidue g beta (Nat.size (Fintype.card F)-1)
  have congru : g ∣ trace-raw := by
    apply AdjoinRoot.mk_eq_mk.mp
    have same := traceResidue_congr ch g beta (Nat.size (Fintype.card F)-1) 1
    rw [Nat.mul_one,←hs] at same
    exact same
  have small : trace.natDegree < g.natDegree := traceResidue_degree g beta _ gm rfl gp bd _
  have degrees : trace.degree < g.degree := by
    rw [degree_eq_natDegree gm.ne_zero]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast small)
  change trace=raw%ₘg
  calc
    trace = trace%ₘg := ((modByMonic_eq_self_iff gm).2 degrees).symm
    _ = raw%ₘg := modByMonic_eq_of_dvd_sub gm congru

theorem oddResidue_eq_splitter {F : Type*} [Field F] [Fintype F] (ch : ringChar F≠2)
    (g beta : F[X]) (gm : g.Monic) (gp : 0 < g.natDegree) :
    (beta^(Fintype.card F/2))%ₘg-(1 : F[X]) = ((splitter F).comp beta)%ₘg := by
  have hodd := FiniteField.odd_card_of_char_ne_two ch
  have half : (Fintype.card F-1)/2=Fintype.card F/2 := by omega
  have unit : (1 : F[X])%ₘg=1 := by
    apply (modByMonic_eq_self_iff gm).2
    rw [degree_one,degree_eq_natDegree gm.ne_zero]
    exact_mod_cast gp
  rw [splitter,if_neg ch,half,sub_comp,pow_comp,X_comp,one_comp,sub_modByMonic,unit]

set_option maxHeartbeats 1000000 in
theorem scalarTrace_correct [Fintype F] (code : Program) (input : Input F) (t entry ret e : ℕ)
    (g beta : F[X]) (ch : ringChar F=2) (ep : 0 < e) (gm : g.Monic) (gd : g.natDegree=e)
    (small : beta.natDegree < e)
    (fetch : ∀ j < 63, code[entry+j]?=(scalarTraceCode entry ret)[j]?)
    (ready : SplitTestReady (run code input t) entry e (Fintype.card F) g beta) :
    let q := Fintype.card F
    let n := Nat.size q-1
    SplitTestResult (run code input t) (run code input (t+traceLoopFuel e n+1)) ret e q g
      (((splitter F).comp beta)%ₘg) := by
  let q := Fintype.card F
  let n := Nat.size q-1
  have ftrace : ∀ j < 62, code[entry+j]?=(traceLoopCode entry)[j]? := by
    intro j hj
    rw [fetch j (by omega),scalarTraceCode,List.getElem?_append_left (by rwa [traceLoopCode_length])]
  have fback : code[entry+62]?=some (.jump ret) := by
    rw [fetch 62 (by decide),scalarTraceCode,List.getElem?_append_right (by rw [traceLoopCode_length]),
      traceLoopCode_length]
    rfl
  have mem : TraceMemory (run code input t) e g beta 0 := ⟨ready.modulus,ready.base,
    fun i hi => by rw [ready.zero _ (by omega) (by omega),coeff_zero],
    fun i hi => ready.zero _ (by omega) (by omega)⟩
  let mid := t+traceLoopFuel e n
  have loop : TraceLoopResult (run code input t) (run code input mid) (entry+62) e n g beta :=
    traceLoop_correct code input t entry e n g beta ftrace ready.pc ready.live ready.ports mem
      ready.traceCount gm gd ep small
  have go : run code input (mid+1) = {run code input mid with pc:=ret} := by
    rw [run]
    simp [step,loop.pc,loop.live,fback]
  change SplitTestResult (run code input t) (run code input (mid+1)) ret e q g _
  rw [go]
  refine ⟨rfl,loop.live,?_,loop.contents.modulus,?_,?_,?_,?_,?_⟩
  · exact ⟨loop.ports.width,loop.ports.sample,loop.ports.square,loop.ports.trace,loop.ports.one,
      loop.ports.temp,loop.ports.zero⟩
  · have eq := traceResidue_eq_splitter ch g beta gm (gd.symm ▸ ep) (gd.symm ▸ small)
    intro i hi
    exact (loop.contents.trace i hi).trans (by rw [eq])
  · change (run code input mid).fieldOps ≤ _
    rw [loop.charge]
    apply Nat.add_le_add_left
    have aq : n ≤ Nat.size q := Nat.sub_le _ _
    have ee : e ≤ e^2 := by simpa [pow_two] using Nat.mul_le_mul_left e (show 1 ≤ e by omega)
    have term : 4*e*e+e ≤ 9*e^2 := by nlinarith
    exact (Nat.mul_le_mul aq term).trans_eq (Nat.mul_comm _ _)
  · exact loop.space.trans (max_le_max_left _ (by omega))
  · intro r hr
    exact loop.nats _ (by omega) (Or.inr (by omega)) (by omega)
  · intro i hi
    exact loop.frame _ (by omega)

/-- Natural instructions and the two unit writes seed the existing modular
power subroutine. The exponent uses the exact odd-field half-cardinality. -/
def oddTestFuel (e q : ℕ) : ℕ :=
  20+(4+4*(Nat.size (q/2)-1)+1)+(Nat.size (q/2)*powerRoundFuel e+2)+2

attribute [local irreducible] run

set_option maxHeartbeats 2600000 in
theorem oddTest_correct [Fintype F] (code : Program) (input : Input F) (t entry ret e : ℕ)
    (g beta : F[X]) (ch : ringChar F ≠ 2) (ep : 0 < e) (gm : g.Monic) (gd : g.natDegree=e)
    (small : beta.natDegree < e)
    (fetch : ∀ j < 177, code[entry+j]?=(oddTestCode entry ret)[j]?)
    (ready : SplitTestReady (run code input t) entry e (Fintype.card F) g beta) :
    let q := Fintype.card F
    SplitTestResult (run code input t) (run code input (t+oddTestFuel e q)) ret e q g
      (((splitter F).comp beta)%ₘg) := by
  let q := Fintype.card F
  let n := q/2
  let s := run code input t
  let a := controlTape oddSetup
  let b : Program := [.natDiv 14 135 128,.fieldConst 22 1,.fieldConst 18 1]
  let c := highestMaskCode (entry+20)
  let d := modularPowerCode (entry+28)
  let p : Program := [.fieldSub 18 18 22,.jump ret]
  have whole : ∀ j < (a++b++c++d++p).length, code[entry+j]?=(a++b++c++d++p)[j]? := by
    change ∀ j < (oddTestCode entry ret).length, _
    rwa [oddTestCode_length]
  have la : a.length=17 := rfl
  have lab : (a++b).length=20 := rfl
  have labc : (a++b++c).length=28 := rfl
  have labcd : (a++b++c++d).length=175 := by
    simp only [List.length_append,show c.length=8 from rfl,show b.length=3 from rfl,
      la,show d.length=147 from modularPowerCode_length _]
  have fseed : ∀ j < 17, code[entry+j]?=a[j]? := by
    simpa only [List.nil_append,List.length_nil,Nat.add_zero,List.append_assoc,la] using
      (ddf_fetch code [] a (b++c++d++p) entry (by simpa only [List.nil_append,List.append_assoc] using whole))
  have fhead : ∀ j < 3, code[entry+17+j]?=b[j]? := by
    simpa only [la,show b.length=3 from rfl] using
      (ddf_fetch code a b (c++d++p) entry (by simpa only [List.append_assoc] using whole))
  have fmask : ∀ j < 8, code[entry+20+j]?=c[j]? := by
    simpa only [lab,show c.length=8 from rfl] using
      (ddf_fetch code (a++b) c (d++p) entry (by simpa only [List.append_assoc] using whole))
  have fpow : ∀ j < 147, code[entry+28+j]?=d[j]? := by
    simpa only [labc,show d.length=147 from modularPowerCode_length _] using
      (ddf_fetch code (a++b++c) d p entry whole)
  have ftail : ∀ j < 2, code[entry+175+j]?=p[j]? := by
    simpa only [labcd,show p.length=2 from rfl,List.append_nil] using
      (ddf_fetch code (a++b++c++d) p [] entry (by simpa only [List.append_nil] using whole))
  have f0 : code[entry+17]?=some (.natDiv 14 135 128) := by simpa [b] using fhead 0 (by decide)
  have f1 : code[entry+18]?=some (.fieldConst 22 1) := fhead 1 (by decide)
  have f2 : code[entry+19]?=some (.fieldConst 18 1) := fhead 2 (by decide)
  have fs : code[entry+175]?=some (.fieldSub 18 18 22) := by simpa [p] using ftail 0 (by decide)
  have fj : code[entry+176]?=some (.jump ret) := ftail 1 (by decide)
  let t1 := t+17
  let t2 := t1+1
  let t3 := t2+1
  let t4 := t3+1
  let t5 := t4+4+4*(Nat.size n-1)+1
  let t6 := t5+Nat.size n*powerRoundFuel e+2
  let x1 := run code input t1
  let x2 := run code input t2
  let x3 := run code input t3
  let x4 := run code input t4
  let x5 := run code input t5
  let x6 := run code input t6
  have setup : x1=afterControls s oddSetup :=
    controls_on_run code input t entry oddSetup fseed ready.pc ready.live
  have pc1 : x1.pc=entry+17 := (congrArg State.pc setup).trans
    ((afterControls_frame s oddSetup).1.trans (by rw [ready.pc]; rfl))
  have live1 : x1.status=.running := (congrArg State.status setup).trans
    ((afterControls_frame s oddSetup).2.1.trans ready.live)
  have r120 : s.naturals 120=e := ready.ports.width
  have r121 : s.naturals 121=e+1 := ready.ports.sample
  have r122 : s.naturals 122=4*e+1 := ready.ports.square
  have r123 : s.naturals 123=3*e+1 := ready.ports.trace
  have r124 : s.naturals 124=1 := ready.ports.one
  have r130 : s.naturals 130=0 := ready.ports.zero
  have regValues : x1.naturals 17=e ∧ x1.naturals 18=3*e+1 ∧ x1.naturals 19=5*e+1 ∧
      x1.naturals 20=9*e+1 ∧ x1.naturals 21=e+1 ∧ x1.naturals 22=2*e+1 ∧
      x1.naturals 23=4*e+1 ∧ x1.naturals 24=7*e+1 ∧ x1.naturals 128=2 := by
    rw [setup]
    simp [afterControls,oddSetup,bankAssignment,Assignment.apply,nextNat,r120,r121,r122,r123,r124,r130,Nat.mul_comm]
  obtain ⟨r17,r18,r19,r20,r21,r22,r23,r24,r128⟩ := regValues
  have frameSetup (j : ℕ) (hj : 120 ≤ j) (ne : j ≠ 128) : x1.naturals j=s.naturals j := by
    rw [setup]
    apply afterControls_preserves
    simp [oddSetup,bankAssignment,assignmentDestination]
    omega
  have q1 : x1.naturals 135=q := (frameSetup _ (by decide) (by decide)).trans ready.qReg
  have divStep : x2=nextNat x1 14 n := by
    change run code input (t1+1) = _
    rw [run]
    change step code x1 = _
    simp [step,pc1,live1,f0,q1,r128,n]
  have unitStep : x3=nextField x2 (2*e+1) 1 [] 0 := by
    change run code input (t2+1) = _
    rw [run]
    change step code x2 = _
    simp [step,divStep,nextNat,pc1,live1,f1,r22,Nat.add_assoc]
  have accuStep : x4=nextField x3 (3*e+1) 1 [] 0 := by
    change run code input (t3+1) = _
    rw [run]
    change step code x3 = _
    simp [step,unitStep,divStep,nextField,touch,nextNat,pc1,live1,f2,r18,Nat.add_assoc]
  have initial : x4=nextField (nextField (nextNat x1 14 n) (2*e+1) 1 [] 0) (3*e+1) 1 [] 0 := by
    rw [accuStep,unitStep,divStep]
  have x4pc : x4.pc=entry+20 := by rw [initial]; simp [nextNat,nextField,touch,pc1,Nat.add_assoc]
  have x4live : x4.status=.running := by rw [initial]; exact live1
  have x4exp : x4.naturals 14=n := by rw [initial]; simp [nextNat,nextField,touch]
  have npos : 0 < n := by
    have hq : 2 ≤ q := Fintype.one_lt_card
    exact Nat.div_pos hq (by decide)
  have hmask := highestMask_correct (code:=code) (input:=input) (entry:=entry+20) fmask n t4 npos x4pc x4live x4exp
  obtain ⟨maskPC,maskValue,mf⟩ := hmask
  have maskLive : x5.status=.running := mf.1.trans x4live
  have keepMask (j : ℕ) (p₀ : j≠15) (p₁ : j≠40) (p₂ : j≠42) (p₃ : j≠43) :
      x5.naturals j=x4.naturals j :=
    mf.2.2.2.2 j p₀ p₁ p₂ p₃
  have maskv : powerMask (Nat.size n)=2^(Nat.size n-1) := by
    cases h : Nat.size n with
    | zero => have := Nat.size_pos.mpr npos; omega
    | succ j => simp [powerMask]
  have keepX4 (j : ℕ) (ne : j≠14) : x4.naturals j=x1.naturals j := by
    rw [initial]
    simp [nextNat,nextField,touch,Function.update_of_ne,ne]
  have regs : PowerRegs x5 e n (powerMask (Nat.size n)) := by
    refine ⟨(keepMask _ (by decide) (by decide) (by decide) (by decide)).trans x4exp,
      maskValue.trans maskv.symm,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r17
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r18
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r19
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r20
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r21
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r22
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r23
      | exact ((keepMask _ (by decide) (by decide) (by decide) (by decide)).trans
          (keepX4 _ (by decide))).trans r24
  have x1f : x1.fields=s.fields := (congrArg State.fields setup).trans (afterControls_frame s oddSetup).2.2.1
  have x1s : x1.fieldSpace=s.fieldSpace := (congrArg State.fieldSpace setup).trans (afterControls_frame s oddSetup).2.2.2.2
  have x1o : x1.fieldOps=s.fieldOps := (congrArg State.fieldOps setup).trans (afterControls_frame s oddSetup).2.2.2.1
  have seedMem : x5.fields=Function.update (Function.update s.fields (2*e+1) 1) (3*e+1) 1 := by
    calc
      _ = x4.fields := mf.2.1
      _ = _ := by rw [initial]; simp [nextNat,nextField,touch,x1f]
  have unchanged (j : ℕ) (h0 : j≠2*e+1) (h1 : j≠3*e+1) : x5.fields j=s.fields j := by
    rw [seedMem,Function.update_of_ne h1,Function.update_of_ne h0]
  have unit : x5.fields (2*e+1)=1 := by
    rw [seedMem,Function.update_of_ne (by omega : 2*e+1≠3*e+1),Function.update_self]
  have acc : x5.fields (3*e+1)=1 := by rw [seedMem,Function.update_self]
  have banks : PowerBanks x5 e g beta 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      rw [unchanged _ (by omega) (by omega)]
      exact ready.modulus _ hj
    · intro j hj
      rw [unchanged _ (by omega) (by omega)]
      exact ready.base _ hj
    · intro j hj
      by_cases eq : j=0
      · subst j; simpa using unit
      · rw [unchanged _ (by omega) (by omega),ready.zero _ (by omega) (by omega)]
        simp [coeff_one,eq]
    · intro j hj
      by_cases eq : j=0
      · subst j; simpa using acc
      · rw [unchanged _ (by omega) (by omega),ready.zero _ (by omega) (by omega)]
        simp [coeff_one,eq]
    · intro j hj
      rw [unchanged _ (by omega) (by omega)]
      exact ready.zero _ (by omega) (by omega)
    · intro j hj
      rw [unchanged _ (by omega) (by omega)]
      exact ready.zero _ (by omega) (by omega)
  have x5ops : x5.fieldOps=s.fieldOps := by
    calc
      _ = x4.fieldOps := mf.2.2.1
      _ = _ := by rw [initial]; simp [nextField,nextNat,touch,x1o]
  have x5space : x5.fieldSpace ≤ max s.fieldSpace (9*e+3) := by
    rw [show x5.fieldSpace=x4.fieldSpace from mf.2.2.2.1,initial]
    simp only [nextField,touch,nextNat,List.foldl_cons,List.foldl_nil,x1s]
    exact max_le (max_le (le_max_left _ _) ((show 2*e+1+1 ≤ 9*e+3 by omega).trans (le_max_right _ _)))
      ((show 3*e+1+1 ≤ 9*e+3 by omega).trans (le_max_right _ _))
  have power := modularPower_framed_correct code input t5 (entry+28) e n g beta fpow ep gm gd small
    maskPC maskLive regs banks
  obtain ⟨powerPC,powerLive,powerReg,powerMem,powerOps,powerSpace,powerKeep,powerFrame⟩ := power
  let x7 := run code input (t6+1)
  let x8 := run code input (t6+1+1)
  have pc6 : x6.pc=entry+175 := powerPC.trans (by omega)
  have live6 : x6.status=.running := powerLive
  have addrU : x6.naturals 22=2*e+1 := powerReg.one
  have addrA : x6.naturals 18=3*e+1 := powerReg.acc
  have sub : x7=nextField x6 (3*e+1) (x6.fields (3*e+1)-x6.fields (2*e+1)) [3*e+1,2*e+1] 1 := by
    change run code input (t6+1) = _
    rw [run]
    change step code x6 = _
    simp [step,pc6,live6,fs,addrU,addrA]
  have pc7 : x7.pc=entry+176 := by rw [sub]; simp [nextField,touch,pc6,Nat.add_assoc]
  have live7 : x7.status=.running := by rw [sub]; exact live6
  have exit : x8={x7 with pc:=ret} := by
    change run code input ((t6+1)+1) = _
    rw [run]
    change step code x7 = _
    simp [step,pc7,live7,fj]
  have clock : t+oddTestFuel e q=t6+1+1 := by
    dsimp [oddTestFuel,n,t6,t5,t4,t3,t2,t1]
    omega
  change SplitTestResult s (run code input (t+oddTestFuel e q)) ret e q g _
  rw [clock]
  change SplitTestResult s x8 ret e q g _
  rw [exit]
  have nframe (j : ℕ) (hj : 120 ≤ j) (ne : j≠128) : x7.naturals j=s.naturals j := by
    rw [sub]
    exact (powerKeep _ (by omega)).trans ((keepMask _ (by omega) (by omega) (by omega) (by omega)).trans
      ((keepX4 _ (by omega)).trans (frameSetup _ hj ne)))
  refine ⟨rfl,live7,ready.ports.congr ?_,?_,?_,?_,?_,fun j hj => nframe _ (by omega) (by omega),?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    exact nframe _ (by omega) (by omega)
  · intro i hi
    have h0 : i≠3*e+1 := by omega
    change x7.fields i=_
    rw [sub]
    simpa [nextField,touch,Function.update_of_ne h0] using powerMem.modulus _ hi
  · have ident := oddResidue_eq_splitter ch g beta gm (gd.symm ▸ ep)
    intro i hi
    rw [←ident,coeff_sub]
    change x7.fields (3*e+1+i)=_
    rw [sub]
    by_cases hz : i=0
    · subst i
      have a0 : x6.fields (3*e+1)=(beta^n%ₘg).coeff 0 := by simpa only [Nat.add_zero] using powerMem.acc 0 ep
      have u0 : x6.fields (2*e+1)=(1 : F[X]).coeff 0 := by simpa only [Nat.add_zero] using powerMem.unit 0 ep
      simp [nextField,touch,a0,u0,n,q]
    · have ne : 3*e+1+i≠3*e+1 := by omega
      simpa [nextField,touch,Function.update_of_ne ne,coeff_one,hz] using powerMem.acc i hi
  · change x7.fieldOps ≤ _
    rw [sub]
    dsimp [nextField,touch]
    rw [show x6.fieldOps=x5.fieldOps+Nat.size n*(8*e*e) from powerOps,x5ops]
    have nle : Nat.size n ≤ Nat.size q := Nat.size_le_size (Nat.div_le_self _ _)
    have mul := Nat.mul_le_mul_right (8*e*e) nle
    have eq8 : Nat.size q*(8*e*e)=8*(e^2*Nat.size q) := by ring
    rw [eq8] at mul
    have sqpos : 1 ≤ e^2*Nat.size q := by
      have qpos : 0<Nat.size q := lt_of_lt_of_le (Nat.size_pos.mpr npos) nle
      exact Nat.succ_le_of_lt (Nat.mul_pos (pow_pos ep 2) qpos)
    have eq9 : 9*e^2*Nat.size q=9*(e^2*Nat.size q) := by ring
    rw [eq9]
    omega
  · change x7.fieldSpace ≤ _
    rw [sub]
    simp only [nextField,touch,List.foldl_cons,List.foldl_nil]
    have low (u : ℕ) (hu : u≤9*e+3) : u≤max s.fieldSpace (9*e+3) :=
      hu.trans (le_max_right _ _)
    have base := powerSpace.trans (max_le x5space (le_max_right _ _))
    exact max_le (max_le (max_le base (low _ (by omega))) (low _ (by omega))) (low _ (by omega))
  · intro j hj
    have keep : x7.fields j=x6.fields j := by
      rw [sub]
      simp [nextField,touch,Function.update_of_ne (by omega : j≠3*e+1)]
    exact keep.trans ((powerFrame _ hj).trans (unchanged _ (by omega) (by omega)))

end ANTLocal.Ch20.B2Machine
end
