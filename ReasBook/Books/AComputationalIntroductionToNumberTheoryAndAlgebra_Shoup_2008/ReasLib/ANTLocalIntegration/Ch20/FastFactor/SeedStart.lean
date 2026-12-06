/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusSeed
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SqrtControl
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Seed
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine

def degreeCopy : Program := [.natConst 60 0,.natAdd 60 17 60]
def startCode : Program := seedCode ++ (degreeCopy ++ sqrtControlCode 179)

theorem covers_parts {P a b : Program} {e : ℕ} (h : Covers P e (a++b)) :
    Covers P e a ∧ Covers P (e+a.length) b := by
  constructor
  · intro j hj
    exact (h j (by simp; omega)).trans (List.getElem?_append_left hj)
  · intro j hj
    simpa only [Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      using h (a.length+j) (by simp; omega)

set_option maxRecDepth 8192 in
theorem startCode_length : startCode.length=186 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seed_sqrt_run {F : Type*} [Field F] (P : Program) (f : F[X]) (m q : ℕ)
    (hm : f.Monic) (hd : 0<f.natDegree) (hq : 0<q) (loc : Covers P 0 startCode) :
    let d := f.natDegree
    let I := polynomialInput [m,q] [f]
    ∃ fuel, let z := run P I fuel
            z.pc=186 ∧ z.status=.running ∧ z.naturals 700=m ∧ z.naturals 63=1 ∧
            z.naturals 85=d.sqrt+1 ∧ z.naturals 64=d.sqrt+2 ∧ PowerRegs z d q 0 ∧
            PowerBanks z d f (X%ₘf) ((X^q)%ₘf) ∧
            z.fieldOps=(if d=1 then 1 else 0)+q.size*(8*d*d) ∧ z.fieldSpace ≤ 9*d+3 ∧
            ∀ i, 9*d+3 ≤ i → z.fields i=0 := by
  let d := f.natDegree
  let I := polynomialInput [m,q] [f]
  obtain ⟨seed,tail⟩ := covers_parts (a:=seedCode) loc
  have sl : seedCode.length=177 := by decide
  rw [sl] at tail
  obtain ⟨copy,sqrt⟩ := covers_parts (a:=degreeCopy) tail
  obtain ⟨t,pc,live,count,regs,banks,fee,space,empty⟩ := seed_frobenius_run P f m q hm hd hq seed
  let s := run P I t
  let u := nextNat s 60 0
  let v := nextNat u 60 d
  have a : P[177]?=some (.natConst 60 0) := copy 0 (by decide)
  have b : P[178]?=some (.natAdd 60 17 60) := copy 1 (by decide)
  change s.pc=177 at pc
  change s.status=.running at live
  change PowerRegs s d q 0 at regs
  have first : run P I (t+1)=u := by
    change step P s=u
    simp [step,u,pc,live,a]
  have second : run P I (t+2)=v := by
    change step P (run P I (t+1))=v
    rw [first]
    simp [step,u,v,nextNat,pc,live,b,regs.width]
  let T := t+2+2+4*d.sqrt+3
  let z := run P I T
  obtain ⟨endPc,runStatus,one,block,degree,fields,ops,room,fr⟩ :=
    sqrt_control_run P I (t+2) 179 d sqrt (by rw [second]; change s.pc+1+1=179; rw [show s.pc=177 from pc])
      (by rw [second]; exact live) (by rw [second]; simp [v,nextNat])
  rw [second] at fields ops room fr
  have eq : z.fields=s.fields := fields
  have frame (i : ℕ) (a : i≠60) (b : i≠63) (c : i≠64) (e : i≠85) (g : i≠86) :
      z.naturals i=s.naturals i := by
    simpa only [v,u,nextNat,Function.update_of_ne a] using fr i b c e g
  refine ⟨T,endPc,runStatus,(frame 700 (by decide) (by decide) (by decide) (by decide) (by decide)).trans count,
    one,block,degree,?_,?_,ops.trans fee,room.le.trans space,fun i hi=> (congrFun eq i).trans (empty i hi)⟩
  · exact ⟨(frame 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.exp,
      (frame 15 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.mask,
      (frame 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.width,
      (frame 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.acc,
      (frame 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.work,
      (frame 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.scratch,
      (frame 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.base,
      (frame 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.one,
      (frame 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.pick,
      (frame 24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans regs.out⟩
  · exact ⟨fun i hi => (congrFun eq _).trans (banks.modulus i hi),
      fun i hi => (congrFun eq _).trans (banks.base i hi),
      fun i hi => (congrFun eq _).trans (banks.unit i hi),
      fun i hi => (congrFun eq _).trans (banks.acc i hi),
      fun i hi => (congrFun eq _).trans (banks.workZero i hi),
      fun i hi => (congrFun eq _).trans (banks.outZero i hi)⟩

end ANTLocal.Ch20.FastFactor.Seed
