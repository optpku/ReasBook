/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandEntry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandLoop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff

structure MapPC where
  reset : ℕ
  ddf : ℕ
  entry : ℕ
  head : ℕ
  load : ℕ
  ret : ℕ
  drain : ℕ
  fin : ℕ
  even : ℕ
  odd : ℕ

def layout (B : FieldRAM.Program) : MapPC :=
  let reset := (oddPrefix B 0).length
  let ddf := reset+26
  let entry := ddf+4*DdfMachine.ddfProgram.length
  let head := entry+74
  let load := head+2
  let ret := load+35
  let drain := ret+62
  let fin := drain+56
  let even := fin+(Tag.postCode fin).length
  let odd := even+4*(CompactFactor.tape false).length
  ⟨reset,ddf,entry,head,load,ret,drain,fin,even,odd⟩

def assemble (B : FieldRAM.Program) (p : MapPC) :=
  oddPrefix B p.reset ++ (Reset.code p.reset p.ddf ++ (bankCode p.ddf p.entry DdfMachine.ddfProgram ++
  (Boot.code p.entry ++ (chooseCode p.drain p.load ++ (Load.code p.load p.even p.odd ++
  ((Save.code p.ret ++ Advance.code p.head) ++ (Drain.code p.drain ++ (Tag.postCode p.fin ++
  (randomBank p.even p.ret (CompactFactor.tape false) ++ randomBank p.odd p.ret (CompactFactor.tape true))))))))))

def czTape (B : FieldRAM.Program) := assemble B (layout B)

theorem all_sites (B : FieldRAM.Program) :
  let p:=layout B
  let P:=czTape B
  Placed P 0 (oddPrefix B p.reset) ∧ Placed P p.reset (Reset.code p.reset p.ddf) ∧
  Placed P p.ddf (bankCode p.ddf p.entry DdfMachine.ddfProgram) ∧ Placed P p.entry (Boot.code p.entry) ∧
  LoopSites P p.head p.load p.even p.odd p.ret p.drain p.fin := by
  let p:=layout B
  let P:=czTape B
  have id : Placed P 0 (assemble B p):= by intro i _;simp only [Nat.zero_add];rfl
  unfold assemble at id
  obtain ⟨start,remain⟩:=placed_append id
  have off : 0+(oddPrefix B p.reset).length=p.reset := by
    change 0+(oddPrefix B p.reset).length=(oddPrefix B 0).length
    simp only [oddPrefix,List.length_append,Odd.bankCode_length,Nat.zero_add]
  rw [off] at remain
  obtain ⟨reset,remain⟩:=placed_append remain
  have s2 : p.reset+(Reset.code p.reset p.ddf).length=p.ddf:=rfl
  rw [s2] at remain
  obtain ⟨ddf,remain⟩:=placed_append remain
  have s3 : p.ddf+(bankCode p.ddf p.entry DdfMachine.ddfProgram).length=p.entry:=by rw [bankCode_length];rfl
  rw [s3] at remain
  obtain ⟨entry,remain⟩:=placed_append remain
  have s4 : p.entry+(Boot.code p.entry).length=p.head:=rfl
  rw [s4] at remain
  obtain ⟨head,remain⟩:=placed_append remain
  have s5 : p.head+(chooseCode p.drain p.load).length=p.load:=rfl
  rw [s5] at remain
  obtain ⟨load,remain⟩:=placed_append remain
  have s6 : p.load+(Load.code p.load p.even p.odd).length=p.ret:=rfl
  rw [s6] at remain
  obtain ⟨ret,remain⟩:=placed_append remain
  have s7 : p.ret+(Save.code p.ret ++ Advance.code p.head).length=p.drain:=rfl
  rw [s7] at remain
  obtain ⟨drain,remain⟩:=placed_append remain
  have s8 : p.drain+(Drain.code p.drain).length=p.fin:=rfl
  rw [s8] at remain
  obtain ⟨fin,remain⟩:=placed_append remain
  obtain ⟨ev,od⟩:=placed_append remain
  change Placed P (p.even+(randomBank p.even p.ret (CompactFactor.tape false)).length) _ at od
  rw [randomBank_length] at od
  exact ⟨start,reset,ddf,entry,⟨head,load,ev,od,ret,drain,fin,rfl⟩⟩
end ANTLocal.Ch20.CantorZassenhaus.Agenda
