/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.CopyNatural
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PaddedTransfer
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open ANTLocal.Computation EDFMachine Berlekamp
namespace Transfer

/-- Odd argument registers are private to the sequential DDF/EDF caller. -/
abbrev source := 121
abbrev target := 123
abbrev count := 125
abbrev width := 127
def CallerCell (i : ℕ) : Prop := i % 2 = 0 ∨ 115 < i

def nSetup := [NatCommand.constant 29 0,.constant 27 1,.constant 25 2,.add 17 source 29,
  .add 19 target 29,.add 21 count 29,.constant 23 2]
def nSegment (e : ℕ) := controlCode nSetup ++ SfdTransfer.nCopy (e+7)

theorem words {F : Type*} [Field F] (P : Program) (e : ℕ) (s : State F) (a b n : ℕ)
    (loc : Placed P e (nSegment e)) (pc : s.pc=e) (go : s.status=.running)
    (src : s.naturals source=a) (dst : s.naturals target=b) (cnt : s.naturals count=n)
    (bOK : 32≤b ∨ b%2=0) (aOK : ∀ i<n,CallerCell (a+2*i))
    (sep : ∀ i<n,∀ j<n,a+2*i ≠ b+2*j) :
    ∃ k t,DetPath P s t k ∧ t.pc=e+14 ∧ t.status=.running ∧
      (∀ i<n,t.naturals (b+2*i)=s.naturals (a+2*i)) ∧
      (∀ i,CallerCell i → (∀ j<n,i≠b+2*j) → t.naturals i=s.naturals i) ∧
      t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
  obtain ⟨set,rest⟩:=placed_append loc
  let v:=controlState nSetup s
  have head:DetPath P s v 7:=control_run P e nSetup s set pc go
  have walk:SfdTransfer.Walk v (e+7) a b n 2:=by
    refine ⟨?_,go,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [v,nSetup,controlState,NatCommand.apply,NatCommand.effect,pc,src,dst,cnt]
  have keep(i : ℕ) (ok : CallerCell i) : v.naturals i=s.naturals i:=by
    unfold CallerCell at ok
    simp (disch:=omega) [v,nSetup,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have readable(i : ℕ) (ok : CallerCell i) : ¬SfdTransfer.ports i:=by
    simp only [CallerCell,SfdTransfer.ports,SfdTransfer.srcR,SfdTransfer.dstR,SfdTransfer.cntR,SfdTransfer.tempR] at *;omega
  obtain ⟨t,copy,ended,values,frame,fs,op,space⟩:=copy_nats P (e+7) a b n 2 v rest walk bOK
    (fun i hi => readable _ (aOK i hi)) sep
  exact ⟨_,t,head.trans copy,ended.pc,ended.live,fun i hi=>(values i hi).trans (keep _ (aOK i hi)),
    fun i ok off=>(frame i (readable _ ok) off).trans (keep _ ok),fs,op,space⟩

def fSetup := [NatCommand.constant 113 0,.constant 115 1,.add 101 source 113,
  .add 103 target 113,.add 105 count 113,.add 107 width 113,.constant 109 2,.constant 111 2]
def fSegment (e : ℕ) := controlCode fSetup ++ PaddedTransfer.code (e+8)

theorem coefficients {F : Type*} [Field F] (P : Program) (e : ℕ) (s : State F) (a b m n : ℕ)
    (loc : Placed P e (fSegment e)) (pc : s.pc=e) (go : s.status=.running)
    (src : s.naturals source=a) (dst : s.naturals target=b) (cnt : s.naturals count=m)
    (extent : s.naturals width=n) (sep : ∀ i j,i<j → j<n → b+2*i ≠ a+2*j) :
    ∃ k t,DetPath P s t k ∧ t.pc=e+18 ∧ t.status=.running ∧
      (∀ i<n,t.fields (b+2*i)=if i<m then s.fields (a+2*i) else 0) ∧
      (∀ i,(∀ j<n,i≠b+2*j) → t.fields i=s.fields i) ∧
      (∀ i,CallerCell i → t.naturals i=s.naturals i) ∧ t.fieldOps=s.fieldOps ∧
      t.fieldSpace≤max s.fieldSpace (max (a+2*n+1) (b+2*n+1)) := by
  obtain ⟨set,rest⟩:=placed_append loc
  let v:=controlState fSetup s
  have pre:DetPath P s v 8:=control_run P e fSetup s set pc go
  have at_:PaddedTransfer.At (e+8) a b m n 2 2 v := by
    refine ⟨?_,go,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [v,fSetup,controlState,NatCommand.apply,NatCommand.effect,pc,src,dst,cnt,extent]
  obtain ⟨k,t,path,end_,fr,op,space,data,fields⟩:=PaddedTransfer.run P (e+8) a b m n 2 2 v rest at_ (by decide) sep
  refine ⟨_,t,pre.trans path,end_.pc,end_.live,data,fields,?_,op,space⟩
  intro i hi
  unfold CallerCell at hi
  rw [fr i (by unfold PaddedTransfer.src;omega) (by unfold PaddedTransfer.dst;omega)
    (by unfold PaddedTransfer.ndata;omega) (by unfold PaddedTransfer.width;omega)]
  simp (disch:=omega) [v,fSetup,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]

end Transfer
end ANTLocal.Ch20.CantorZassenhaus
