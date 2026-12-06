/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_ScaleCopy
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_DivisionScan
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace ANTLocal.Ch17.UnitDivisionMachine

open ANTLocal.Computation
open ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput
open Polynomial

/-- Rescale the stored quotient into the output bank, scan the remainder's
canonical width, and copy it immediately after the quotient. Both zero
polynomials receive one output cell, even if their input banks were empty. -/
def packCode (entry : ℕ) : Program :=
  [.natSub 41 33 32, .natAdd 49 35 32, .natConst 50 0,
   .natAdd 51 41 20, .natAdd 53 36 20] ++
  scaleCopyCode (entry+5) ++
  [.branchNatEq 41 20 (entry+14) (entry+16), .fieldConst 20 0, .natConst 41 1,
   .natAdd 49 35 20, .natAdd 42 32 20] ++
  scanRemainderCode (entry+18) ++
  [.branchNatEq 32 20 (entry+28) (entry+29), .fieldConst 49 0,
   .natAdd 50 41 20, .natAdd 51 42 20] ++
  copyBankCode (entry+31) ++
  [.natConst 0 2, .natAdd 1 41 42, .natAdd 2 41 20, .natAdd 3 42 20, .halt]

@[simp] theorem packCode_length (entry : ℕ) : (packCode entry).length=44 := rfl

private def PreservesPackRegisters {F : Type*} (s z : State F) : Prop :=
  z.naturals 20=s.naturals 20 ∧ z.naturals 32=s.naturals 32 ∧
  z.naturals 35=s.naturals 35

private theorem from_copy_frame {F : Type*} {s z : State F} (f : copyNaturalFrame s z) :
    PreservesPackRegisters s z ∧ z.naturals 41=s.naturals 41 ∧ z.naturals 42=s.naturals 42 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> exact f _ (by decide) (by decide) (by decide) (by decide) (by decide)

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

private abbrev PackLoaded (code : Program) (entry : ℕ) : Prop :=
  ∀ j < (packCode entry).length, code[entry+j]?=(packCode entry)[j]?

private theorem pack_addr_setup (fetch : PackLoaded code entry)
    (time e w U Z : ℕ)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r20 : (run code input time).naturals 20=0)
    (r32 : (run code input time).naturals 32=e) (r33 : (run code input time).naturals 33=w)
    (r35 : (run code input time).naturals 35=U) (r36 : (run code input time).naturals 36=Z) :
    let s := run code input time
    let z := run code input (time+5)
    z.pc=entry+5 ∧ z.status=.running ∧
      z.naturals 49=U+e ∧ z.naturals 50=0 ∧ z.naturals 51=w-e ∧ z.naturals 53=Z ∧
      z.naturals 41=w-e ∧ PreservesPackRegisters s z ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have f0 : code[entry]?=some (.natSub 41 33 32) := by
    have h : code[entry+0]?=some (.natSub 41 33 32) := fetch 0 (by rw [packCode_length]; decide)
    simpa only [Nat.add_zero] using h
  have f1 : code[entry+1]?=some (.natAdd 49 35 32) := fetch 1 (by rw [packCode_length]; decide)
  have f2 : code[entry+2]?=some (.natConst 50 0) := fetch 2 (by rw [packCode_length]; decide)
  have f3 : code[entry+3]?=some (.natAdd 51 41 20) := fetch 3 (by rw [packCode_length]; decide)
  have f4 : code[entry+4]?=some (.natAdd 53 36 20) := fetch 4 (by rw [packCode_length]; decide)
  simp only [run]
  simp [step, pc, live, f0,f1,f2,f3,f4, nextNat, Nat.add_assoc, r20,r32,r33,r35,r36,
    PreservesPackRegisters]

private abbrev packQuotJump (slots : ℕ) : ℕ := if slots=0 then 5 else 3

private theorem pack_quotient_header (fetch : PackLoaded code entry)
    (time e slots U : ℕ)
    (pc : (run code input time).pc=entry+13) (live : (run code input time).status=.running)
    (r20 : (run code input time).naturals 20=0)
    (r32 : (run code input time).naturals 32=e) (r35 : (run code input time).naturals 35=U)
    (r41 : (run code input time).naturals 41=slots) :
    let s := run code input time
    let z := run code input (time+packQuotJump slots)
    z.pc=entry+18 ∧ z.status=.running ∧
      z.naturals 41=max slots 1 ∧ z.naturals 42=e ∧ z.naturals 49=U ∧
      PreservesPackRegisters s z ∧
      z.fields=(if slots=0 then Function.update s.fields 0 0 else s.fields) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace 1 := by
  have f13 : code[entry+13]?=some (.branchNatEq 41 20 (entry+14) (entry+16)) := fetch 13 (by rw [packCode_length]; decide)
  have f14 : code[entry+14]?=some (.fieldConst 20 0) := fetch 14 (by rw [packCode_length]; decide)
  have f15 : code[entry+15]?=some (.natConst 41 1) := fetch 15 (by rw [packCode_length]; decide)
  have f16 : code[entry+16]?=some (.natAdd 49 35 20) := fetch 16 (by rw [packCode_length]; decide)
  have f17 : code[entry+17]?=some (.natAdd 42 32 20) := fetch 17 (by rw [packCode_length]; decide)
  by_cases hz : slots=0
  · simp only [packQuotJump, hz, if_true, run]
    simp [step, pc, live, r20, r32, r35, r41, f13,f14,f15,f16,f17,
      nextNat,nextField,touch, Nat.add_assoc, hz, PreservesPackRegisters]
  · simp only [packQuotJump, hz, if_false, run]
    rw [max_eq_left (by omega : 1≤slots)]
    simp [step, pc, live, r20,r32,r35,r41, f13,f16,f17, nextNat,
      Nat.add_assoc, hz, PreservesPackRegisters]

private abbrev packRemJump (e : ℕ) : ℕ := if e=0 then 4 else 3

private theorem pack_remainder_header (fetch : PackLoaded code entry)
    (time e U qLen rLen : ℕ)
    (pc : (run code input time).pc=entry+27) (live : (run code input time).status=.running)
    (r20 : (run code input time).naturals 20=0) (r32 : (run code input time).naturals 32=e)
    (r41 : (run code input time).naturals 41=qLen) (r42 : (run code input time).naturals 42=rLen)
    (r49 : (run code input time).naturals 49=U) :
    let s := run code input time
    let z := run code input (time+packRemJump e)
    z.pc=entry+31 ∧ z.status=.running ∧
      z.naturals 49=U ∧ z.naturals 50=qLen ∧ z.naturals 51=rLen ∧
      z.naturals 20=0 ∧ z.naturals 41=qLen ∧ z.naturals 42=rLen ∧
      z.fields=(if e=0 then Function.update s.fields U 0 else s.fields) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace (U+1) := by
  have f27 : code[entry+27]?=some (.branchNatEq 32 20 (entry+28) (entry+29)) := fetch 27 (by rw [packCode_length]; decide)
  have f28 : code[entry+28]?=some (.fieldConst 49 0) := fetch 28 (by rw [packCode_length]; decide)
  have f29 : code[entry+29]?=some (.natAdd 50 41 20) := fetch 29 (by rw [packCode_length]; decide)
  have f30 : code[entry+30]?=some (.natAdd 51 42 20) := fetch 30 (by rw [packCode_length]; decide)
  by_cases hz : e=0
  · simp only [packRemJump, hz, if_true, run]
    simp [step, pc, live, r20,r32,r41,r42,r49, f27,f28,f29,f30, hz,
      nextNat,nextField,touch, Nat.add_assoc]
  · simp only [packRemJump, hz, if_false, run]
    simp [step, pc, live, r20,r32,r41,r42,r49, f27,f29,f30, hz, nextNat, Nat.add_assoc]

private theorem pack_halt (fetch : PackLoaded code entry)
    (time qLen rLen : ℕ)
    (pc : (run code input time).pc=entry+39) (live : (run code input time).status=.running)
    (r20 : (run code input time).naturals 20=0)
    (r41 : (run code input time).naturals 41=qLen) (r42 : (run code input time).naturals 42=rLen) :
    let s := run code input time
    let z := run code input (time+5)
    z.status=.done ∧ z.naturals 0=2 ∧ z.naturals 1=qLen+rLen ∧
      z.naturals 2=qLen ∧ z.naturals 3=rLen ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace (qLen+rLen) := by
  have f39 : code[entry+39]?=some (.natConst 0 2) := fetch 39 (by rw [packCode_length]; decide)
  have f40 : code[entry+40]?=some (.natAdd 1 41 42) := fetch 40 (by rw [packCode_length]; decide)
  have f41 : code[entry+41]?=some (.natAdd 2 41 20) := fetch 41 (by rw [packCode_length]; decide)
  have f42 : code[entry+42]?=some (.natAdd 3 42 20) := fetch 42 (by rw [packCode_length]; decide)
  have f43 : code[entry+43]?=some .halt := fetch 43 (by rw [packCode_length]; decide)
  simp only [run]
  simp [step, pc, live, r20,r41,r42, f39,f40,f41,f42,f43, nextNat, Nat.add_assoc]

private theorem pack_read_output (z : State F) (q r : F[X])
    (r0 : z.naturals 0=2)
    (r1 : z.naturals 1=(q.natDegree+1)+(r.natDegree+1))
    (r2 : z.naturals 2=q.natDegree+1)
    (r3 : z.naturals 3=r.natDegree+1)
    (ql : ∀ i<q.natDegree+1, z.fields i=q.coeff i)
    (rl : ∀ i<r.natDegree+1, z.fields ((q.natDegree+1)+i)=r.coeff i) :
    readOutput z=⟨[q.natDegree+1,r.natDegree+1], polynomialCoefficients q ++ polynomialCoefficients r⟩ := by
  simp only [readOutput, r0, r1, Output.mk.injEq]
  constructor
  · simp [List.ofFn_succ, r2, r3]
  · unfold polynomialCoefficients
    rw [List.ofFn_add]
    congr 1
    · congr 1
      funext i
      exact ql i.val i.isLt
    · congr 1
      funext i
      exact rl i.val i.isLt

attribute [local irreducible] run


/-- State of the program after quotient rescaling and before the remainder
scan. The output and remainder banks are disjoint at this point. -/
private structure PackScanReady {F : Type*} [Ring F] (s z : State F)
    (entry e U slots cap : ℕ) (q r : F[X]) : Prop where
  pc : z.pc=entry+18
  live : z.status=.running
  zero : z.naturals 20=0
  eReg : z.naturals 32=e
  qLen : z.naturals 41=q.natDegree+1
  width : z.naturals 42=e
  source : z.naturals 49=U
  qBank : ∀ i<q.natDegree+1, z.fields i=q.coeff i
  rBank : ∀ i<e, z.fields (U+i)=r.coeff i
  ops : z.fieldOps=s.fieldOps+slots
  space : z.fieldSpace≤cap

set_option maxHeartbeats 800000 in
private theorem pack_prepare_scan {F : Type*} [CommRing F] [Nontrivial F]
    {code : Program} {input : Input F} {entry : ℕ}
    (fetch : ∀ j < (packCode entry).length, code[entry+j]?=(packCode entry)[j]?)
    (time e w U Z cap : ℕ) (p r : F[X]) (c : F)
    (le : e≤w) (bank : U+w≤Z) (scratch : Z+1≤cap)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r20 : (run code input time).naturals 20=0)
    (r32 : (run code input time).naturals 32=e) (r33 : (run code input time).naturals 33=w)
    (r35 : (run code input time).naturals 35=U) (r36 : (run code input time).naturals 36=Z)
    (room : (run code input time).fieldSpace≤cap)
    (const : (run code input time).fields Z=c)
    (quot : ∀ i<w-e, (run code input time).fields (U+(e+i))=p.coeff i)
    (rem : ∀ i<e, (run code input time).fields (U+i)=r.coeff i)
    (qwidth : (C c*p).natDegree+1=max (w-e) 1) (qzero : w-e=0 → C c*p=0)
    (fits : (C c*p).natDegree+1+(r.natDegree+1)≤U) :
    ∃ fuel, PackScanReady (run code input time) (run code input (time+fuel))
      entry e U (w-e) cap (C c*p) r := by
  let s := run code input time
  let q := C c*p
  let qLen := q.natDegree+1
  let rLen := r.natDegree+1
  let slots := w-e
  have fits' : qLen+rLen≤U := fits
  have slotsU : slots≤U := by
    have hqWidth : qLen=max slots 1 := qwidth
    have h : slots≤qLen := by rw [hqWidth]; exact le_max_left slots 1
    omega
  have fs : ∀ j<8, code[(entry+5)+j]?=(scaleCopyCode (entry+5))[j]? := by
    intro j hj
    have h := fetch (5+j) (by simp only [packCode_length]; omega)
    rw [← Nat.add_assoc] at h
    refine h.trans ?_
    interval_cases j <;> rfl
  let t1 := time+5
  obtain ⟨pc1,live1,a49,a50,a51,a53,a41,regs1,fld1,ops1,sp1⟩ :=
    pack_addr_setup fetch time e w U Z pc live r20 r32 r33 r35 r36
  let t2 := t1+2+6*slots+1
  obtain ⟨pc2,live2,ops2,sp2,fr2,quot2,_,_,rest2⟩ :=
    scaleCopy_correct fs t1 (U+e) 0 Z slots (Or.inr (by omega))
      (Or.inr (by omega)) pc1 live1 a49 a50 a51 a53
  obtain ⟨regs2,b41,_⟩ := from_copy_frame fr2
  let t3 := t2+packQuotJump slots
  obtain ⟨pc3,live3,bq,b42,b49,regs3,field3,ops3,sp3⟩ :=
    pack_quotient_header fetch t2 e slots U (by simpa only [t2,Nat.add_assoc] using pc2)
      live2 (regs2.1.trans (regs1.1.trans r20)) (regs2.2.1.trans (regs1.2.1.trans r32))
      (regs2.2.2.trans (regs1.2.2.trans r35)) (b41.trans a41)
  have q3 (i : ℕ) (hi : i<qLen) : (run code input t3).fields i=q.coeff i := by
    rw [field3]
    by_cases hz : slots=0
    · have qwidth' : qLen = max slots 1 := qwidth
      have qi : qLen=1 := by simpa [hz] using qwidth'
      have ei : i=0 := by omega
      subst i
      simp [hz, show q=0 from qzero hz]
    · have qn : qLen=slots := qwidth.trans (max_eq_left (by omega))
      simp only [if_neg hz]
      have eq := quot2 i (by omega)
      simp only [zero_add] at eq
      rw [eq, fld1, const, show U+e+i=U+(e+i) by omega, quot i (by omega)]
      simp [q, mul_comm]
  have rem3 (i : ℕ) (hi : i<e) : (run code input t3).fields (U+i)=r.coeff i := by
    rw [field3]
    have hne : U+i≠0 := by dsimp [qLen,rLen] at fits'; omega
    have a : (if slots = 0 then Function.update (run code input t2).fields 0 0
      else (run code input t2).fields) (U+i) = (run code input t2).fields (U+i) := by
      split <;> simp [Function.update_of_ne hne]
    rw [a, rest2 _ (Or.inr (by omega)), fld1, rem i hi]

  have room2 : (run code input t2).fieldSpace≤cap := by
    refine sp2.trans ?_
    rw [sp1]
    exact max_le room (max_le (by omega) (max_le (by omega) scratch))
  have room3 : (run code input t3).fieldSpace≤cap := sp3.trans (max_le room2 (by omega))
  have clock : time+(t3-time)=t3 := by
    dsimp [t3,t2,t1]
    omega
  refine ⟨t3-time,?_⟩
  rw [clock]
  refine ⟨pc3,live3,regs3.1.trans (regs2.1.trans (regs1.1.trans r20)),
    regs3.2.1.trans (regs2.2.1.trans (regs1.2.1.trans r32)), bq.trans qwidth.symm,
    b42,b49,q3,rem3,?_,room3⟩
  rw [ops3,ops2,ops1]

set_option maxHeartbeats 800000 in
private theorem pack_finish_scan {F : Type*} [Ring F]
    {code : Program} {input : Input F} {entry : ℕ}
    (fetch : PackLoaded code entry) (time t3 e U slots cap : ℕ) (q r : F[X])
    (ready : PackScanReady (run code input time) (run code input t3) entry e U slots cap q r)
    (rdegree : r.degree < (e : WithBot ℕ))
    (fits' : q.natDegree+1+(r.natDegree+1)≤U)
    (spaceU : U+max e 1≤cap) :
    ∃ fuel, let z := run code input (t3+fuel)
    z.status=.done ∧
      readOutput z=⟨[q.natDegree+1,r.natDegree+1],
        polynomialCoefficients q ++ polynomialCoefficients r⟩ ∧
      z.fieldOps≤(run code input time).fieldOps+slots+e ∧ z.fieldSpace≤cap := by
  let qLen := q.natDegree+1
  let rLen := r.natDegree+1
  have rwidth : rLen≤max e 1 := by
    by_cases hz : r=0
    · simp [rLen,hz]
    · rw [degree_eq_natDegree hz, Nat.cast_lt] at rdegree
      exact (show rLen≤e by simpa [rLen] using rdegree).trans (le_max_left _ _)
  have fw : ∀ j<9, code[(entry+18)+j]?=(scanRemainderCode (entry+18))[j]? := by
    intro j hj
    have h := fetch (18+j) (by simp only [packCode_length]; omega)
    rw [← Nat.add_assoc] at h
    refine h.trans ?_
    interval_cases j <;> rfl
  have fc : ∀ j<8, code[(entry+31)+j]?=(copyBankCode (entry+31))[j]? := by
    intro j hj
    have h := fetch (31+j) (by simp only [packCode_length]; omega)
    rw [← Nat.add_assoc] at h
    refine h.trans ?_
    interval_cases j <;> rfl
  obtain ⟨scanFuel, pc4, live4, r42, fr4, fld4, ops4, sp4⟩ :=
    scanRemainder_correct fw t3 U e r ready.pc ready.live ready.source ready.width rdegree ready.rBank
  let t4 := t3+scanFuel
  have reg4 (i : ℕ) (a : i≠40) (b : i≠42) (c' : i≠43) (d : i≠44) :
      (run code input t4).naturals i = (run code input t3).naturals i := fr4 i a b c' d
  have r20' : (run code input t4).naturals 20=0 :=
    (reg4 20 (by decide) (by decide) (by decide) (by decide)).trans
      ready.zero
  have r32' : (run code input t4).naturals 32=e :=
    (reg4 32 (by decide) (by decide) (by decide) (by decide)).trans
      ready.eReg
  have r41' : (run code input t4).naturals 41=qLen :=
    (reg4 41 (by decide) (by decide) (by decide) (by decide)).trans ready.qLen
  have r49' : (run code input t4).naturals 49=U :=
    (reg4 49 (by decide) (by decide) (by decide) (by decide)).trans ready.source
  let t5 := t4+packRemJump e
  obtain ⟨pc5,live5,c49,c50,c51,c20,c41,c42,fld5,ops5,sp5⟩ :=
    pack_remainder_header fetch t4 e U qLen rLen (by simpa [Nat.add_assoc] using pc4)
      live4 r20' r32' r41' r42 r49'
  have q5 (i : ℕ) (hi : i<qLen) : (run code input t5).fields i=q.coeff i := by
    have out : i≠U := by omega
    have eq : (run code input t5).fields i = (run code input t4).fields i := by
      rw [fld5]
      split
      · exact Function.update_of_ne out _ _
      · rfl
    exact eq.trans ((congrFun fld4 i).trans (ready.qBank i hi))
  have r5 (i : ℕ) (hi : i<rLen) : (run code input t5).fields (U+i)=r.coeff i := by
    rw [fld5]
    by_cases he : e=0
    · have hr : r=0 := by
        by_contra hn
        rw [degree_eq_natDegree hn, Nat.cast_lt] at rdegree
        omega
      have hrl : rLen=1 := by simp [rLen,hr]
      have i0 : i=0 := by omega
      subst i
      simp [he, hr]
    · have hie : i<e := by
        have h : max e 1=e := max_eq_left (by omega)
        omega
      rw [if_neg he]
      exact (congrFun fld4 _).trans (ready.rBank i hie)
  let t6 := t5+2+6*rLen+1
  obtain ⟨pc6,live6,ops6,sp6,fr6,rem6,rest6⟩ :=
    copyBank_correct fc t5 U qLen rLen (Or.inr fits') pc5 live5 c49 c50 c51
  obtain ⟨regs6,d41,d42⟩ := from_copy_frame fr6
  let t7 := t6+5
  obtain ⟨done,o0,o1,o2,o3,fld7,ops7,sp7⟩ :=
    pack_halt fetch t6 qLen rLen (by simpa only [t6,Nat.add_assoc] using pc6)
      live6 (regs6.1.trans c20) (d41.trans c41) (d42.trans c42)
  have out7 := pack_read_output (run code input t7) q r o0 o1 o2 o3
    (fun i hi => by rw [fld7, rest6 i (Or.inl hi), q5 i hi])
    (fun i hi => by rw [fld7, rem6 i hi, r5 i hi])
  have opsFinal : (run code input t7).fieldOps≤(run code input time).fieldOps+slots+e := by
    rw [ops7, ops6, ops5]
    refine ops4.trans ?_
    rw [ready.ops]
  have room4 : (run code input t4).fieldSpace≤cap := sp4.trans (max_le ready.space (by omega))
  have room5 : (run code input t5).fieldSpace≤cap := sp5.trans (max_le room4 (by omega))
  have room6 : (run code input t6).fieldSpace≤cap := sp6.trans (max_le room5 (max_le (by omega) (by omega)))
  have room7 : (run code input t7).fieldSpace≤cap := by rw [sp7]; exact max_le room6 (by omega)

  refine ⟨t7-t3,?_⟩
  have ht : t3+(t7-t3)=t7 := by
    dsimp [t7,t6,t5,t4]
    omega
  rw [ht]
  exact ⟨done, out7, opsFinal, room7⟩

/-- The final state contains the canonical dense quotient and remainder.
Only quotient rescaling and the remainder scan charge field operations here. -/
theorem pack_correct {F : Type*} [CommRing F] [Nontrivial F]
    {code : Program} {input : Input F} {entry : ℕ}
    (fetch : ∀ j < (packCode entry).length, code[entry+j]?=(packCode entry)[j]?)
    (time e w U Z cap : ℕ) (p r : F[X]) (c : F)
    (le : e≤w) (bank : U+w≤Z) (scratch : Z+1≤cap)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r20 : (run code input time).naturals 20=0) (_r21 : (run code input time).naturals 21=1)
    (r32 : (run code input time).naturals 32=e) (r33 : (run code input time).naturals 33=w)
    (r35 : (run code input time).naturals 35=U) (r36 : (run code input time).naturals 36=Z)
    (room : (run code input time).fieldSpace≤cap)
    (const : (run code input time).fields Z=c)
    (quot : ∀ i<w-e, (run code input time).fields (U+(e+i))=p.coeff i)
    (rem : ∀ i<e, (run code input time).fields (U+i)=r.coeff i)
    (qwidth : (C c*p).natDegree+1=max (w-e) 1) (qzero : w-e=0 → C c*p=0)
    (rdegree : r.degree < (e : WithBot ℕ))
    (fits : (C c*p).natDegree+1+(r.natDegree+1)≤U) :
    ∃ fuel, let s := run code input time
    let z := run code input (time+fuel)
    z.status=.done ∧
      readOutput z=⟨[(C c*p).natDegree+1,r.natDegree+1],
        polynomialCoefficients (C c*p) ++ polynomialCoefficients r⟩ ∧
      z.fieldOps≤s.fieldOps+(w-e)+e ∧ z.fieldSpace≤cap := by
  obtain ⟨fuel, ready⟩ := pack_prepare_scan fetch time e w U Z cap p r c le bank scratch
    pc live r20 r32 r33 r35 r36 room const quot rem qwidth qzero fits
  obtain ⟨extra, done, output, ops, sp⟩ := pack_finish_scan fetch time (time+fuel) e U
    (w-e) cap (C c*p) r ready rdegree fits (by omega)
  refine ⟨fuel+extra, ?_⟩
  rw [← Nat.add_assoc]
  exact ⟨done,output,ops,sp⟩

end ANTLocal.Ch17.UnitDivisionMachine
