/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandCheckpoint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandBootstrap
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

private theorem run_finite {F : Type*} [Ring F] (code : FieldRAM.Program) (I : FieldRAM.Input F) (fuel : ℕ) :
    FiniteMemory (FieldRAM.run code I fuel) := by
  induction fuel with
  | zero => exact FiniteMemory.initial _
  | succ n ih => exact ih.step _

theorem ready_after_ddf {F : Type*} [Field F] [Fintype F] (P : Program)
    (C e go entry : ℕ) (f : F[X]) (st t : State F) (book bs : List (F[X]×ℕ)) (fuel : ℕ)
    (ddf : SfdDdfResult f C e go entry st t book bs fuel) (positive : 0<f.natDegree)
    (finite : FiniteMemory t) (loc : Placed P entry (Boot.code entry)) :
    ∃ ticks z, DetPath P t z ticks ∧ Ready C (entry+74) f book bs [] (bandsH (f.natDegree+1))
      (bandsA (f.natDegree+1)) z ∧ z.fieldOps=t.fieldOps := by
  let R:=squarefreeProduct book
  let w:=f.natDegree+1
  let q:=Fintype.card F
  let I:=polynomialInput [q] [R]
  let v:=FieldRAM.run DdfMachine.ddfProgram I fuel
  have rad:=radical_spec book ddf.sfd positive
  have math : MathState R bs []:= ⟨fun b hb=>band_valid ddf.decomp rad.2.1 hb,fun p hp=>by contradiction,
    by simpa only [List.map_nil,List.prod_nil,one_mul] using ddf.decomp.2.2⟩
  have rd:=rad.2.2.2.1
  obtain ⟨_,_,limH,limA⟩:=math.sizes (w:=w) (by dsimp [w,R];omega)
  obtain ⟨n0,n2,data⟩:=Tables.of_output ddf.bank ddf.output
  have atE : t.pc=entry:=by rw [ddf.bank.pc];simp [withPriorCharge,ddf.done_]
  have nh(i)(od:i%2=1)(large:7 ≤ i) : t.naturals i=st.naturals i:=by
    simpa only [oddCell,show 2*(i/2)+1=i by omega] using ddf.bank.keptNat (i/2) (by omega)
  have fs(i)(od:i%2=1) : t.fields i=st.fields i:=by
    simpa only [oddCell,show 2*(i/2)+1=i by omega] using ddf.bank.keptField (i/2)
  have h : ∀ i,i<2*book.length → t.naturals (Tag.heldH w+4*i)=(blockHeaders book)[i]?.getD 0 :=by
    intro i hi;rw [nh _ (by unfold Tag.heldH;omega) (by unfold Tag.heldH archiveNat;omega)]
    simpa only [Tag.heldH,Nat.add_right_comm] using ddf.archive.header i hi
  have a : ∀ i,i<(blockData book).length → t.fields (Tag.heldA w+4*i)=(blockData book)[i]?.getD 0:=by
    intro i hi; rw [fs _ (by unfold Tag.heldA;omega),List.getElem?_eq_getElem hi,Option.getD_some]
    simpa only [Tag.heldA,Nat.add_right_comm] using ddf.archive.saved i hi
  obtain ⟨ticks,z,path,pc,live,regs,layers,window,ev,spent,room⟩:=Boot.run P entry w q book bs t loc atE
    ddf.bank.live (by dsimp [w];omega) ((block_dimensions book ddf.sfd positive).1.trans (by dsimp [w];omega))
    limH limA ((nh _ (by decide) (by decide)).trans ddf.archive.card) ((nh _ (by decide) (by decide)).trans ddf.archive.original)
    ((nh _ (by decide) (by decide)).trans ddf.archive.count) n0 n2 data h a
  have width : I.fields.length=R.natDegree+1:=by simp [I,polynomialInput,polynomialCoefficients]
  have bound : v.fieldSpace≤operandLimit w :=
    (show v.fieldSpace≤I.fields.length+(13*R.natDegree+10) from ddf.space).trans (by
      rw [width];unfold operandLimit;dsimp [w,R];omega)
  have clean(i)(hi:operandLimit w ≤ i) : z.fields (2*i)=0 :=
    (ev i).trans ((ddf.bank.field i).trans ((run_finite DdfMachine.ddfProgram I fuel).fields i (bound.trans hi)))
  have sf := ddf.archive.linearSpace
  have sc : st.fieldSpace≤capacity C f.natDegree:=sf.trans (by
    unfold capacity;rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  have four : 4*w≤capacity C f.natDegree:=by
    dsimp [w,capacity];nlinarith only [Nat.zero_le (C*(f.natDegree+1)),Nat.mul_le_mul_left (f.natDegree+1) (show 1≤f.natDegree+1 by omega)]
  have dt : t.fieldSpace≤capacity C f.natDegree:=ddf.bank.space.trans (max_le (max_le sc four)
    ((Nat.mul_le_mul_left 2 bound).trans (room_child _ _)))
  have small : bandsA w+4*w+1≤capacity C f.natDegree :=
    (show bandsA w+4*w+1≤yieldA w+4*w+1 by unfold bandsA yieldA;omega).trans (saved_room ..)
  exact ⟨ticks,z,path,⟨pc,live,finite_after_path path finite,room.trans (max_le dt small),clean,regs,layers,window,math⟩,spent⟩
end ANTLocal.Ch20.CantorZassenhaus.Agenda
