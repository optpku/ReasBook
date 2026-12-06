/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SquarefreeDdf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.ClearDdfBank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandCheckpoint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandBootstrap
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine EDFAccounting Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer
open CantorZassenhaus CantorZassenhaus.Agenda

private theorem run_finite {F : Type*} [Ring F] (code : FieldRAM.Program) (I : FieldRAM.Input F) (fuel : ℕ) :
    FiniteMemory (FieldRAM.run code I fuel) := by
  induction fuel with
  | zero => exact FiniteMemory.initial _
  | succ n ih => exact ih.step _

def fastRoom (A K d : ℕ) := A+K*(d.sqrt+1)+1

theorem fastRoom_bound (A K d : ℕ) :
    2*(d+1+K*d*(d.sqrt+1))+2≤capacity (fastRoom A K d) d := by
  unfold capacity fastRoom;ring_nf;omega

/-- The old SFD ledger and the newly computed degree bands survive the high-bank cleanup. -/
theorem ready_after_fast_ddf {F : Type*} [Field F] [Fintype F] (P : Program)
    (body : FieldRAM.Program) (A K e go entry : ℕ) (f : F[X]) (st t : State F) (book bs : List (F[X]×ℕ)) (fuel : ℕ)
    (ddf : RadicalDdfResult body f A K e go entry st t book bs fuel) (positive : 0<f.natDegree)
    (finite : FiniteMemory t) (loc : Placed P entry (Boot.code entry))
    (reclaim : Placed P (entry+74) (clearDdfCode (entry+74) K)) :
    ∃ ticks z, DetPath P t z ticks ∧ Ready (fastRoom A K f.natDegree) (entry+108) f book bs [] (bandsH (f.natDegree+1))
      (bandsA (f.natDegree+1)) z ∧ z.fieldOps=t.fieldOps := by
  let R:=squarefreeProduct book
  let w:=f.natDegree+1
  let q:=Fintype.card F
  let I:=polynomialInput [q] [R]
  let v:=FieldRAM.run body I fuel
  let C:=fastRoom A K f.natDegree
  have rad:=radical_spec book ddf.split positive
  have math : MathState R bs []:= ⟨fun b hb=>band_valid ddf.classified rad.2.1 hb,fun p hp=>by contradiction,
    by simpa only [List.map_nil,List.prod_nil,one_mul] using ddf.classified.2.2⟩
  have rd:=rad.2.2.2.1
  obtain ⟨_,_,limH,limA⟩:=math.sizes (w:=w) (by dsimp [w,R];omega)
  obtain ⟨n0,n2,data⟩:=Tables.of_output ddf.bank ddf.output
  have atE : t.pc=entry:=by rw [ddf.bank.pc];simp [withPriorCharge,ddf.halt]
  have nh(i)(od:i%2=1)(large:7 ≤ i) : t.naturals i=st.naturals i:=by
    simpa only [oddCell,show 2*(i/2)+1=i by omega] using ddf.bank.keptNat (i/2) (by omega)
  have fs(i)(od:i%2=1) : t.fields i=st.fields i:=by
    simpa only [oddCell,show 2*(i/2)+1=i by omega] using ddf.bank.keptField (i/2)
  have h : ∀ i,i<2*book.length → t.naturals (Tag.heldH w+4*i)=(blockHeaders book)[i]?.getD 0 :=by
    intro i hi;rw [nh _ (by unfold Tag.heldH;omega) (by unfold Tag.heldH archiveNat;omega)]
    simpa only [Tag.heldH,Nat.add_right_comm] using ddf.preserved.header i hi
  have a : ∀ i,i<(blockData book).length → t.fields (Tag.heldA w+4*i)=(blockData book)[i]?.getD 0:=by
    intro i hi; rw [fs _ (by unfold Tag.heldA;omega),List.getElem?_eq_getElem hi,Option.getD_some]
    simpa only [Tag.heldA,Nat.add_right_comm] using ddf.preserved.saved i hi
  obtain ⟨ticks,z,path,pc,live,regs,layers,window,ev,spent,room⟩:=Boot.run P entry w q book bs t loc atE
    ddf.bank.live (by dsimp [w];omega) ((block_dimensions book ddf.split positive).1.trans (by dsimp [w];omega))
    limH limA ((nh _ (by decide) (by decide)).trans ddf.preserved.card) ((nh _ (by decide) (by decide)).trans ddf.preserved.original)
    ((nh _ (by decide) (by decide)).trans ddf.preserved.count) n0 n2 data h a

  let d:=f.natDegree
  let N:=d+1+K*d*(d.sqrt+1)
  have bound : v.fieldSpace≤N := by
    apply ddf.space.trans
    exact Nat.add_le_add (Nat.succ_le_succ rd) (Nat.mul_le_mul (Nat.mul_le_mul_left _ rd)
      (Nat.succ_le_succ (Nat.sqrt_le_sqrt rd)))
  have unused (i : ℕ) (hi : N ≤ i) : z.fields (2*i)=0 :=
    (ev i).trans ((ddf.bank.field i).trans ((run_finite body I fuel).fields i (bound.trans hi)))
  obtain ⟨m,u,cleaned,back,ok,blank,ns,fs,endFee,endSpace⟩ := clear_ddf_run P (entry+74) K d z reclaim pc live regs.width unused
  have sf := ddf.preserved.linearSpace
  have hc : A≤C := by dsimp [C,fastRoom];omega
  have upper : 2*N+2≤capacity C d := by
    exact fastRoom_bound A K d
  have sc : st.fieldSpace≤capacity C d := sf.trans (by
    unfold capacity;rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  have four : 4*w≤capacity C d :=by
    dsimp [w,capacity,d];nlinarith
  have dt : t.fieldSpace≤capacity C d := ddf.bank.space.trans (max_le (max_le sc four)
    ((Nat.mul_le_mul_left 2 bound).trans (by omega)))
  have small : bandsA w+4*w+1≤capacity C d :=
    (show bandsA w+4*w+1≤yieldA w+4*w+1 by unfold bandsA yieldA;omega).trans (saved_room ..)
  exact ⟨ticks+m,u,path.trans cleaned,⟨back.trans (by omega),ok,finite_after_path (path.trans cleaned) finite,
    endSpace.trans (max_le (room.trans (max_le dt small)) upper),fun i _=>blank i,
    regs.frame ns,layers.frame window ns fs,window,math⟩,endFee.trans spent⟩

end ANTLocal.Ch20.FastFactor
