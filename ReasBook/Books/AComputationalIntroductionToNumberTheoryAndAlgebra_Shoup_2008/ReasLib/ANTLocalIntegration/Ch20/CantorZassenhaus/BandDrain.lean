/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandLedger
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagComplete
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda.Drain
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

def args := [NatCommand.constant 145 0,.constant 147 2,.mul 171 outWords 147,.sub Copy.readH outputH 171,
  .mul 171 outCells 147,.sub Copy.readA outputA 171,.constant Copy.writeH 4,.constant Copy.writeA 0,
  .add Copy.nH outWords 145,.add Copy.nA outCells 145]
def lastArgs := [NatCommand.constant 145 0,.add 0 outWords 145,.add 2 outCells 145,
  .add 19 wWord 145,.add 23 blocksWord 145]
def code (e : ℕ) := controlCode args ++ (Copy.code (e+10) ++ controlCode lastArgs)

theorem run {F : Type*} [Field F] (P : Program) (e w q h a : ℕ) (book ys : List (F[X]×ℕ))
    (s : State F) (loc : Placed P e (code e)) (pc : s.pc=e) (live : s.status=.running)
    (reg : Regs s w q book.length 0 h a (blockHeaders ys).length (blockData ys).length)
    (l : Layers s w h a book [] ys) :
    ∃ n z, DetPath P s z n ∧ z.pc=e+56 ∧ z.status=.running ∧
      Tag.Source w book (ys.map Prod.fst) z ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (yieldA w+2*(blockData ys).length+1) := by
  obtain ⟨prepare,rest⟩:=placed_append loc
  obtain ⟨copy,fin⟩:=placed_append rest
  let v:=controlState args s
  have start:DetPath P s v 10:=control_run P e args s prepare pc live
  have vp:v.pc=e+10:=(controlledState_frame args s).1.trans (by rw [pc];rfl)
  have argsP : Copy.Ports v (yieldH w) 4 (yieldA w) 0 (blockHeaders ys).length (blockData ys).length := by
    constructor <;> simp [v,args,controlState,NatCommand.apply,NatCommand.effect,reg.words,reg.cells,
      reg.writeH,reg.writeA,Nat.mul_comm]
  have same(i : ℕ)(hi:i%2=0 ∨ i=wWord ∨ i=blocksWord ∨ i=outWords ∨ i=outCells ∨ 181 < i) :
      v.naturals i=s.naturals i := by
    simp (disch:=omega) [v,args,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      Copy.readH,Copy.writeH,Copy.readA,Copy.writeA,Copy.nH,Copy.nA,wWord,blocksWord,outWords,outCells] at *
  have saved : Tables v (yieldH w) (yieldA w) (blockHeaders ys) (blockData ys) :=
    Tables.move l.output (fun i _=>same _ (by unfold yieldH;omega)) (fun _ _=>rfl)
  obtain ⟨ns,t,path,atT,tGo,tab,nat,field,ops,room⟩:=Copy.run P (e+10) (yieldH w) 4 (yieldA w) 0
    _ _ v copy vp live argsP saved (.inr rfl) (fun i _=>.inr (by unfold yieldH;omega))
    (by unfold yieldH;omega) (by rintro r (rfl|rfl|rfl) <;> simp only [Copy.readA,Copy.writeA,Copy.nA] <;> omega)
    (by unfold yieldA;omega)
  have held(i)(odd:i%2=1)(large:149 < i)(who:i=wWord ∨ i=blocksWord ∨ i=outWords ∨ i=outCells ∨ 181 < i) :
      t.naturals i=s.naturals i := (nat _ (.inr (by omega)) (by omega)).trans (same i (.inr who))
  have dn:= (held outWords (by decide) (by decide) (by simp)).trans reg.words
  have df:= (held outCells (by decide) (by decide) (by simp)).trans reg.cells
  have dw:= (held wWord (by decide) (by decide) (by simp)).trans reg.width
  have db:= (held blocksWord (by decide) (by decide) (by simp)).trans reg.bookCount
  let z:=controlState lastArgs t
  have close : DetPath P t z 5:=control_run P (e+51) lastArgs t fin atT tGo
  have zp:z.pc=e+56:=(controlledState_frame lastArgs t).1.trans (by rw [atT];rfl)
  let xs:=ys.map Prod.fst
  have arr : (xs.map polynomialCoefficients).flatten=blockData ys:=by simp [xs,List.map_map,Function.comp_def,blockData]
  have hdr:=Tag.length_headers ys
  have lastKeep (i)(hi : 23 < i ∧ i≠145 ∨ 2 < i ∧ i%2=0) : z.naturals i=t.naturals i:=by
    simp (disch:=omega) [z,lastArgs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  refine ⟨_,z,(start.trans path).trans close,zp,tGo,?_,ops,room.trans (max_le_max_left _ (max_le le_rfl (by omega)))⟩
  refine ⟨by simp [z,lastArgs,controlState,NatCommand.apply,NatCommand.effect,dw],
    by simp [z,lastArgs,controlState,NatCommand.apply,NatCommand.effect,db],
    by simp [z,lastArgs,controlState,NatCommand.apply,NatCommand.effect,dn,hdr],
    ?_,?_,?_,?_⟩
  · change z.naturals 2=(xs.map polynomialCoefficients).flatten.length
    rw [arr];simp [z,lastArgs,controlState,NatCommand.apply,NatCommand.effect,df]
  · intro i hi
    have small:i<ys.length:=by simpa only [List.length_map] using hi
    have read:=tab.words (2*i) (by rw [hdr];omega)
    have width:=header_width ys ⟨i,small⟩
    change (blockHeaders ys)[2*i]?.getD 0=ys[i].1.natDegree+1 at width
    rw [show 4+2*(2*i)=4+4*i by omega] at read
    exact (lastKeep _ (.inr (by omega))).trans (read.trans (by simpa only [List.getElem_map] using width))
  · intro i hi
    change i<(xs.map polynomialCoefficients).flatten.length at hi
    have small:i<(blockData ys).length:=by rwa [←arr]
    have read: z.fields (2*i)=(blockData ys)[i]?.getD 0:=by
      rw [show z.fields=t.fields from (controlledState_frame lastArgs t).2.2.1];simpa only [Nat.zero_add] using tab.fields i small
    change z.fields (2*i)=(xs.map polynomialCoefficients).flatten[i]
    simpa only [arr,List.getElem?_eq_getElem small,Option.getD_some] using read
  · apply Tag.cells_of_packed
    · intro i hi
      have big : 181 < Tag.heldH w+4*i:=by unfold Tag.heldH archiveNat;omega
      exact (lastKeep _ (.inl (by omega))).trans ((held _ (by unfold Tag.heldH;omega) (by omega) (by omega)).trans (l.bookH i hi))
    · intro i hi
      have rd:= (field (Tag.heldA w+4*i) (by unfold Tag.heldA;omega)).trans (l.bookA i hi)
      rw [show z.fields=t.fields from (controlledState_frame lastArgs t).2.2.1]
      simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using rd

end ANTLocal.Ch20.CantorZassenhaus.Agenda.Drain
