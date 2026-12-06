/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BankTransfer
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandFacts
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

def MetaCell (i : ℕ) : Prop := i%2=0 ∨ 129 < i
structure Tables {F : Type*} [Field F] (s : State F) (H A : ℕ) (hs : List ℕ) (fs : List F) : Prop where
  words : ∀ i,i<hs.length → s.naturals (H+2*i)=hs[i]?.getD 0
  fields : ∀ i,i<fs.length → s.fields (A+2*i)=fs[i]?.getD 0

theorem Tables.of_output {F : Type*} [Field F] {v s : State F} {e ret cap prior : ℕ} {kn : ℕ→ℕ} {kf : ℕ→F}
    (bank : Banked e ret cap kn kf (withPriorCharge prior v) s)
    {xs : List (F[X]×ℕ)} (out : factorizationOutput (FieldRAM.readOutput v) xs) :
    s.naturals 0=(blockHeaders xs).length ∧ s.naturals 2=(blockData xs).length ∧
      Tables s 4 0 (blockHeaders xs) (blockData xs) := by
  obtain ⟨header,fs⟩:=out
  change (FieldRAM.readOutput v).naturals=blockHeaders xs at header
  change (FieldRAM.readOutput v).fields=blockData xs at fs
  have nh:v.naturals 0=(blockHeaders xs).length := by simpa only [FieldRAM.readOutput,List.length_ofFn] using congrArg List.length header
  have nf:v.naturals 1=(blockData xs).length := by simpa only [FieldRAM.readOutput,List.length_ofFn] using congrArg List.length fs
  refine ⟨(bank.nat 0).trans nh,(bank.nat 1).trans nf,?_,?_⟩
  · intro i hi
    have small:i<v.naturals 0:=nh ▸ hi
    have h:=congrArg (fun t : List ℕ => t[i]?.getD 0) header
    simp only [FieldRAM.readOutput,List.getElem?_ofFn,dif_pos small,Option.getD_some] at h
    rw [show 4+2*i=evenCell (i+2) by unfold evenCell;omega,bank.nat]
    exact h
  · intro i hi
    have small:i<v.naturals 1:=nf ▸ hi
    have h:=congrArg (fun t : List F => t[i]?.getD 0) fs
    simp only [FieldRAM.readOutput,List.getElem?_ofFn,dif_pos small,Option.getD_some] at h
    simpa only [Nat.zero_add,evenCell] using (bank.field i).trans h

namespace Copy
abbrev readH := 131
abbrev writeH := 133
abbrev readA := 135
abbrev writeA := 137
abbrev nH := 139
abbrev nA := 141
structure Ports {F : Type*} (s : State F) (h b a c n m : ℕ) : Prop where
  hr : s.naturals readH=h
  hw : s.naturals writeH=b
  fr : s.naturals readA=a
  fw : s.naturals writeA=c
  nn : s.naturals nH=n
  nf : s.naturals nA=m

def nArgs := [NatCommand.constant 129 0,.add Transfer.source readH 129,.add Transfer.target writeH 129,
  .add Transfer.count nH 129]
def fArgs := [NatCommand.constant 129 0,.add Transfer.source readA 129,.add Transfer.target writeA 129,
  .add Transfer.count nA 129,.add Transfer.width nA 129]
def code (e : ℕ) := controlCode nArgs ++ (Transfer.nSegment (e+4) ++
  (controlCode fArgs ++ Transfer.fSegment (e+23)))

theorem run {F : Type*} [Field F] (P : Program) (e h b a c : ℕ) (hs : List ℕ) (fs : List F)
    (s : State F) (loc : Placed P e (code e)) (pc : s.pc=e) (go : s.status=.running)
    (p : Ports s h b a c hs.length fs.length) (input : Tables s h a hs fs) (bOK : 144≤b ∨ b%2=0)
    (highSrc : ∀ i<hs.length,MetaCell (h+2*i))
    (cross : ∀ i<hs.length,∀ j<hs.length,h+2*i≠b+2*j)
    (argsOK : ∀ (r : ℕ), r=readA ∨ r=writeA ∨ r=nA → ∀ i<hs.length,r≠b+2*i)
    (fieldSep : ∀ i j,i<j → j<fs.length → c+2*i ≠ a+2*j) :
    ∃ k t,DetPath P s t k ∧ t.pc=e+41 ∧ t.status=.running ∧ Tables t b c hs fs ∧
      (∀ i,MetaCell i → (∀ j<hs.length,i≠b+2*j) → t.naturals i=s.naturals i) ∧
      (∀ i,(∀ j<fs.length,i≠c+2*j) → t.fields i=s.fields i) ∧ t.fieldOps=s.fieldOps ∧
      t.fieldSpace≤max s.fieldSpace (max (a+2*fs.length+1) (c+2*fs.length+1)) := by
  obtain ⟨s0,more⟩:=placed_append loc
  obtain ⟨words,more⟩:=placed_append more
  obtain ⟨s1,fields⟩:=placed_append more
  let v:=controlState nArgs s
  have start:DetPath P s v 4:=control_run P e nArgs s s0 pc go
  have hp : v.pc=e+4 := by simp [v,nArgs,controlState,NatCommand.apply,pc,Nat.add_assoc]
  have cn : v.naturals Transfer.count=hs.length := by simp [v,nArgs,controlState,NatCommand.apply,NatCommand.effect,p.nn]
  have rH : v.naturals Transfer.source=h := by simp [v,nArgs,controlState,NatCommand.apply,NatCommand.effect,p.hr]
  have wH : v.naturals Transfer.target=b := by simp [v,nArgs,controlState,NatCommand.apply,NatCommand.effect,p.hw]
  have keep0(i : ℕ)(hi : MetaCell i) : v.naturals i=s.naturals i := by
    unfold MetaCell at hi
    simp (disch:=omega) [v,nArgs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      Transfer.source,Transfer.target,Transfer.count]
  have cm(i : ℕ) (hi : MetaCell i) : Transfer.CallerCell i := by unfold MetaCell Transfer.CallerCell at *;omega
  obtain ⟨k,u,ran,pcu,runu,wrote,nframe,uf,uo,us⟩:=Transfer.words P (e+4) v h b hs.length words hp go
    rH wH cn (by omega) (fun i hi => cm _ (highSrc i hi)) cross
  have kept (i : ℕ) (hi : MetaCell i) (no : ∀ j<hs.length,i≠b+2*j) : u.naturals i=s.naturals i :=
    (nframe _ (cm _ hi) no).trans (keep0 i hi)
  have rf := (kept readA (by right;decide) (argsOK readA (by simp))).trans p.fr
  have wf := (kept writeA (by right;decide) (argsOK writeA (by simp))).trans p.fw
  have cf := (kept nA (by right;decide) (argsOK nA (by simp))).trans p.nf
  let x:=controlState fArgs u
  have second:DetPath P u x 5:=control_run P (e+18) fArgs u s1 pcu runu
  have pcx:x.pc=e+23:=by simp [x,fArgs,controlState,NatCommand.apply,pcu,Nat.add_assoc]
  have xKeep(i : ℕ)(hi : MetaCell i) : x.naturals i=u.naturals i:=by
    unfold MetaCell at hi
    simp (disch:=omega) [x,fArgs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      Transfer.source,Transfer.target,Transfer.count,Transfer.width]
  obtain ⟨j,t,copy,pct,run_,out,frame,nt,op,sp⟩:=Transfer.coefficients P (e+23) x a c fs.length fs.length fields pcx runu
    (by simp [x,fArgs,controlState,NatCommand.apply,NatCommand.effect,rf])
    (by simp [x,fArgs,controlState,NatCommand.apply,NatCommand.effect,wf])
    (by simp [x,fArgs,controlState,NatCommand.apply,NatCommand.effect,cf])
    (by simp [x,fArgs,controlState,NatCommand.apply,NatCommand.effect,cf]) fieldSep
  have xf : x.fields=s.fields:=uf
  refine ⟨_,t,(start.trans ran).trans (second.trans copy),pct,run_,⟨?_,?_⟩,?_,?_,op.trans uo,?_⟩
  · intro i hi
    have high : MetaCell (b+2*i) := by
      by_cases even : b%2=0
      · left;omega
      · right;omega
    rw [nt _ (cm _ high),xKeep _ high,wrote _ hi,keep0 _ (highSrc _ hi),input.words _ hi]
  · intro i hi
    rw [out _ hi,if_pos hi,xf,input.fields _ hi]
  · intro i hi off
    exact (nt _ (cm _ hi)).trans ((xKeep _ hi).trans (kept _ hi off))
  · intro i off
    exact (frame _ off).trans (congrFun xf i)
  · change t.fieldSpace≤max s.fieldSpace _
    exact sp.trans (max_le_max_right _ us.le)
end Copy
end ANTLocal.Ch20.CantorZassenhaus
