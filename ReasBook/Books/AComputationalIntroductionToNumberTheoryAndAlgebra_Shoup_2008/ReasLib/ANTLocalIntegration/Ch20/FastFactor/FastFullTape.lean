/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastBandLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff CantorZassenhaus CantorZassenhaus.Agenda

structure FastLayout where
  reset : ℕ
  ddf : ℕ
  entry : ℕ
  wash : ℕ
  load : ℕ
  ret : ℕ
  drain : ℕ
  fin : ℕ
  child : ℕ

def fastLayout (sf dd : FieldRAM.Program) : FastLayout :=
  let reset := (oddPrefix sf 0).length
  let ddf := reset+26
  let entry := ddf+4*dd.length
  let wash := entry+74
  let load := wash+34+2
  let ret := load+35
  let drain := ret+62
  let fin := drain+56
  ⟨reset,ddf,entry,wash,load,ret,drain,fin,fin+(Tag.postCode fin).length⟩

def fastAssemble (sf dd : FieldRAM.Program) (E : Program) (M : ℕ) (p : FastLayout) : Program :=
  oddPrefix sf p.reset ++ (Reset.code p.reset p.ddf ++ (bankCode p.ddf p.entry dd ++
  (Boot.code p.entry ++ (clearDdfCode p.wash M ++ (chooseCode p.drain p.load ++
  (Load.code p.load p.child p.child ++ ((Save.code p.ret ++ Advance.code p.wash) ++
  (Drain.code p.drain ++ (Tag.postCode p.fin ++ randomBank p.child p.ret E)))))))))

def fastFactorTape (sf dd : FieldRAM.Program) (E : Program) (M : ℕ) :=
  fastAssemble sf dd E M (fastLayout sf dd)

theorem fast_sites (sf dd : FieldRAM.Program) (E : Program) (M : ℕ) :
    let p:=fastLayout sf dd
    let P:=fastFactorTape sf dd E M
    Placed P 0 (oddPrefix sf p.reset) ∧ Placed P p.reset (Reset.code p.reset p.ddf) ∧
    Placed P p.ddf (bankCode p.ddf p.entry dd) ∧ Placed P p.entry (Boot.code p.entry) ∧
    FastSites P E M p.wash p.load p.child p.ret p.drain p.fin := by
  let p:=fastLayout sf dd
  let P:=fastFactorTape sf dd E M
  have all : Placed P 0 (fastAssemble sf dd E M p) := by intro j _;rw [Nat.zero_add];rfl
  unfold fastAssemble at all
  obtain ⟨sfd,left⟩:=placed_append all
  have a : 0+(oddPrefix sf p.reset).length=p.reset := by
    change 0+(oddPrefix sf p.reset).length=(oddPrefix sf 0).length
    simp only [oddPrefix,List.length_append,Odd.bankCode_length,Nat.zero_add]
  rw [a] at left
  obtain ⟨reset,left⟩:=placed_append left
  change Placed P p.ddf _ at left
  obtain ⟨bank,left⟩:=placed_append left
  rw [bankCode_length] at left
  change Placed P p.entry _ at left
  obtain ⟨entry,left⟩:=placed_append left
  change Placed P p.wash _ at left
  obtain ⟨wash,left⟩:=placed_append left
  change Placed P (p.wash+34) _ at left
  obtain ⟨head,left⟩:=placed_append left
  change Placed P p.load _ at left
  obtain ⟨load,left⟩:=placed_append left
  change Placed P p.ret _ at left
  obtain ⟨ret,left⟩:=placed_append left
  change Placed P p.drain _ at left
  obtain ⟨drain,left⟩:=placed_append left
  change Placed P p.fin _ at left
  obtain ⟨fin,child⟩:=placed_append left
  exact ⟨sfd,reset,bank,entry,⟨wash,head,load,child,ret,drain,fin,rfl⟩⟩

end ANTLocal.Ch20.FastFactor
