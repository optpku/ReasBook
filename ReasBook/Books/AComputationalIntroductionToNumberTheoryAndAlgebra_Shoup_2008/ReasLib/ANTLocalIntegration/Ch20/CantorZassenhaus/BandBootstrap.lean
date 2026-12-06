/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.SaveOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandLedger
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda.Boot
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

def args := [NatCommand.constant 145 0,.add qWord 15 145,.add wWord 19 145,.add blocksWord 23 145,
  .constant 147 2,.div todoWord 0 147,.constant 171 64,.mul bandH wWord 171,
  .constant 177 8193,.add bandH bandH 177,.constant 171 300,.mul bandA wWord 171,
  .constant 177 1,.add bandA bandA 177,.add outputH bandH 145,.add outputA bandA 145]
def nextArgs := [NatCommand.constant outWords 0,.constant outCells 0,.constant 171 80,
  .mul outputH wWord 171,.constant 177 8193,.add outputH outputH 177,.constant 171 320,
  .mul outputA wWord 171,.constant 177 1,.add outputA outputA 177]
def code (e : ℕ) := controlCode args ++ (Save.code (e+16) ++ controlCode nextArgs)

set_option maxHeartbeats 1200000 in
theorem run {F : Type*} [Field F] (P : Program) (e w q : ℕ) (book bs : List (F[X]×ℕ)) (s : State F)
    (loc : Placed P e (code e)) (pc : s.pc=e) (live : s.status=.running)
    (wpos : 0<w) (count : book.length≤w)
    (limH : (blockHeaders bs).length≤2*w) (limA : (blockData bs).length≤2*w)
    (card : s.naturals 15=q) (org : s.naturals 19=w) (many : s.naturals 23=book.length)
    (n0 : s.naturals 0=(blockHeaders bs).length) (n2 : s.naturals 2=(blockData bs).length)
    (data : Tables s 4 0 (blockHeaders bs) (blockData bs))
    (bookH : ∀ i,i<2*book.length → s.naturals (Tag.heldH w+4*i)=(blockHeaders book)[i]?.getD 0)
    (bookA : ∀ i,i<(blockData book).length → s.fields (Tag.heldA w+4*i)=(blockData book)[i]?.getD 0) :
    ∃ j z, DetPath P s z j ∧ z.pc=e+74 ∧ z.status=.running ∧
      Regs z w q book.length bs.length (bandsH w) (bandsA w) 0 0 ∧
      Layers z w (bandsH w) (bandsA w) book bs [] ∧
      Windows w (bandsH w) (bandsA w) bs [] ∧ (∀ i,z.fields (2*i)=s.fields (2*i)) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace (bandsA w+4*w+1) := by
  obtain ⟨cfg,rest⟩:=placed_append loc
  obtain ⟨copy,finish⟩:=placed_append rest
  let v:=controlState args s
  have prep:DetPath P s v 16:=control_run P e args s cfg pc live
  have vpc:v.pc=e+16:=(controlledState_frame args s).1.trans (by rw [pc];rfl)
  have preserve(i)(keep : i%2=0 ∨ 181 < i) : v.naturals i=s.naturals i:=by
    simp (disch:=omega) [v,args,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      qWord,wWord,blocksWord,todoWord,bandH,bandA,outputH,outputA]
  have vf:v.fields=s.fields:=(controlledState_frame args s).2.2.1
  have vl:v.status=.running:=(controlledState_frame args s).2.1.trans live
  have vo:v.fieldOps=s.fieldOps:=(controlledState_frame args s).2.2.2.1
  have vsp:v.fieldSpace=s.fieldSpace:=(controlledState_frame args s).2.2.2.2
  have table : Tables v 4 0 (blockHeaders bs) (blockData bs):=
    Tables.move data (fun i _=>preserve _ (.inl (by omega))) (fun i _=>congrFun vf _)
  have vh : v.naturals bandH=bandsH w := by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,org,bandsH,Nat.mul_comm,Nat.add_comm]
  have va : v.naturals bandA=bandsA w := by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,org,bandsA,Nat.mul_comm,Nat.add_comm]
  have oh : v.naturals outputH=bandsH w := by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,org,bandsH,Nat.mul_comm,Nat.add_comm]
  have oa : v.naturals outputA=bandsA w := by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,org,bandsA,Nat.mul_comm,Nat.add_comm]
  have large : 190≤bandsH w:=by unfold bandsH;omega
  obtain ⟨ns,t,path,tp,tl,table,nat,field,ops,room⟩:=Save.run P (e+16) _ _ bs v copy vpc vl oh oa large
    (by unfold bandsH;omega) (by unfold bandsA;omega)
    ((preserve _ (.inl rfl)).trans n0) ((preserve _ (.inl rfl)).trans n2) table
  have retained(i)(hi:149 < i ∧ i<190) : t.naturals i=v.naturals i:=nat _ (.inr hi.1) (by omega)
  have width := (retained wWord (by decide)).trans (show v.naturals wWord=w by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,org])
  have cq := (retained qWord (by decide)).trans (show v.naturals qWord=q by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,card])
  have cb := (retained blocksWord (by decide)).trans (show v.naturals blocksWord=book.length by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,many])
  have ct := (retained todoWord (by decide)).trans (show v.naturals todoWord=bs.length by simp [v,args,controlState,NatCommand.apply,NatCommand.effect,n0,Tag.length_headers])
  have ch := (retained bandH (by decide)).trans vh
  have ca := (retained bandA (by decide)).trans va
  let z:=controlState nextArgs t
  have done_ : DetPath P t z 10:=control_run P (e+64) nextArgs t finish tp tl
  have zp : z.pc=e+74:=(controlledState_frame nextArgs t).1.trans (by rw [tp];rfl)
  have zf:z.fields=t.fields:=(controlledState_frame nextArgs t).2.2.1
  have zo:z.fieldOps=t.fieldOps:=(controlledState_frame nextArgs t).2.2.2.1
  have zsp:z.fieldSpace=t.fieldSpace:=(controlledState_frame nextArgs t).2.2.2.2
  have zl:z.status=.running:=(controlledState_frame nextArgs t).2.1.trans tl
  have high(i)(hi:181 < i) : z.naturals i=t.naturals i :=by
    simp (disch:=omega) [z,nextArgs,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      outputH,outputA,outWords,outCells]
  refine ⟨_,z,(prep.trans path).trans done_,zp,zl,?_,?_,?_,?_,zo.trans (ops.trans vo),by rw [zsp,←vsp];exact room.trans (max_le_max_left _ (by omega))⟩
  · constructor <;> simp [z,nextArgs,controlState,NatCommand.apply,NatCommand.effect,width,cq,cb,ct,ch,ca,yieldH,yieldA,Nat.mul_comm,Nat.add_comm]
  · refine ⟨?_,?_,Tables.move table (fun i _=>high _ (by unfold bandsH;omega)) (fun i _=>congrFun zf _),
      ⟨fun i hi=>by contradiction,fun i hi=>by contradiction⟩⟩
    · intro i hi
      have b : 181 < Tag.heldH w+4*i:=by unfold Tag.heldH archiveNat;omega
      exact (high _ b).trans ((nat _ (.inr (by omega)) (by unfold bandsH Tag.heldH archiveNat;omega)).trans
        ((preserve _ (.inr b)).trans (bookH i hi)))
    · intro i hi
      rw [zf]
      have sep:=book_above w wpos
      exact (field _ (by unfold yieldA at sep;unfold bandsA;omega)).trans ((congrFun vf _).trans (bookA i hi))
  · exact ⟨by unfold bandsH;omega,by unfold bandsA;omega,le_rfl,by omega,le_rfl,by omega,Nat.zero_le _,Nat.zero_le _⟩
  · intro i;rw [zf];exact (field _ (by unfold bandsA;omega)).trans (congrFun vf _)
end ANTLocal.Ch20.CantorZassenhaus.Agenda.Boot
