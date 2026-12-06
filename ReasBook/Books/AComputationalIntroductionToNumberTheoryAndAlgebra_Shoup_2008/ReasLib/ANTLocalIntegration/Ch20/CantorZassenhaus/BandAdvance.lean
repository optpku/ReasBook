/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandLedger
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BandLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.SaveOutput
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus.Agenda
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

namespace Advance
def args := [NatCommand.constant 147 1,.constant 177 2,.constant 179 4,.sub todoWord todoWord 147,
  .add bandH bandH 179,.mul 171 Load.keepW 177,.add bandA bandA 171,
  .add outWords outWords 0,.add outCells outCells 2,.mul 171 0 177,.add outputH outputH 171,
  .mul 171 2 177,.add outputA outputA 171]
def code (head : ℕ) : Program := controlCode args ++ [det (.jump head)]

theorem run {F : Type*} [Field F] (P : Program) (e head w q b todo h a nh na n m width : ℕ)
    (s : State F) (loc : Placed P e (code head)) (pc : s.pc=e) (live : s.status=.running)
    (r : Regs s w q b (todo+1) h a nh na) (words : s.naturals 0=n) (cells : s.naturals 2=m)
    (wd : s.naturals Load.keepW=width) :
    ∃ t, DetPath P s t 14 ∧ t.pc=head ∧ t.status=.running ∧
      Regs t w q b todo (h+4) (a+2*width) (nh+n) (na+m) ∧
      (∀ i, 181 < i → t.naturals i=s.naturals i) ∧ t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧
      t.fieldSpace=s.fieldSpace := by
  obtain ⟨start,jump⟩:=placed_append loc
  let z:=controlState args s
  have path:DetPath P s z 13:=control_run P e args s start pc live
  have pc':z.pc=e+13:=(controlledState_frame args s).1.trans (by rw [pc];rfl)
  have jump':P[e+13]?=some (det (.jump head)):=jump 0 (by simp)
  refine ⟨{z with pc:=head},path.trans (B2Machine.jump_run P z jump' pc' live),rfl,live,?_,?_,rfl,rfl,rfl⟩
  · rcases r with ⟨rw0,rq,rb,rc,rh,ra,rwh,rwa,rn,rm⟩
    constructor <;> simp [z,args,controlState,NatCommand.apply,NatCommand.effect,
      rw0,rq,rb,rc,rh,ra,rwh,rwa,rn,rm,words,cells,wd] <;> omega
  · intro i hi
    simp (disch:=omega) [z,args,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      todoWord,bandH,bandA,outputH,outputA,outWords,outCells]

end Advance

theorem commit_band {F : Type*} [Field F] (P : Program) (e head w q h a : ℕ)
    (book rest ys more : List (F[X]×ℕ)) (g : F[X]) (k : ℕ) (s : State F)
    (loc : Placed P e (Save.code e ++ Advance.code head)) (pc : s.pc=e) (live : s.status=.running)
    (r : Regs s w q book.length (rest.length+1) h a (blockHeaders ys).length (blockData ys).length)
    (l : Layers s w h a book ((g,k)::rest) ys) (win : Windows w h a ((g,k)::rest) ys)
    (wp : 0<w) (count : book.length≤w)
    (nfit : (blockHeaders (ys++more)).length≤2*w) (sfit : (blockData (ys++more)).length≤2*w)
    (n0 : s.naturals 0=(blockHeaders more).length) (n2 : s.naturals 2=(blockData more).length)
    (out : Tables s 4 0 (blockHeaders more) (blockData more)) (wd : s.naturals Load.keepW=g.natDegree+1) :
    ∃ j z, DetPath P s z j ∧ z.pc=head ∧ z.status=.running ∧
      Regs z w q book.length rest.length (h+4) (a+2*(g.natDegree+1))
        (blockHeaders (ys++more)).length (blockData (ys++more)).length ∧
      Layers z w (h+4) (a+2*(g.natDegree+1)) book rest (ys++more) ∧
      Windows w (h+4) (a+2*(g.natDegree+1)) rest (ys++more) ∧
      (∀ i,z.fields (2*i)=s.fields (2*i)) ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (yieldA w+4*w+1) := by
  obtain ⟨save,advance⟩:=placed_append loc
  have hn : (blockHeaders (ys++more)).length=(blockHeaders ys).length+(blockHeaders more).length := by
    simp [blockHeaders]
  have hf : (blockData (ys++more)).length=(blockData ys).length+(blockData more).length := by simp [blockData]
  obtain ⟨ns,v,ran,vpc,vlive,table,frN,frF,op,room⟩:=Save.run P e _ _ more s save pc live
    r.writeH r.writeA (by unfold yieldH;omega) (by unfold yieldH;omega) (by unfold yieldA;omega) n0 n2 out
  have l':=l.append win wp count (by omega) frN frF table
  have small (i) (hi : i<190) : ∀ j<(blockHeaders more).length,i≠yieldH w+2*(blockHeaders ys).length+2*j := by
    unfold yieldH;omega
  have vreg(i)(hi : i%2=0 ∨ 149 < i)(sm:i<190) := frN i hi (small i sm)
  have rr : Regs v w q book.length (rest.length+1) h a (blockHeaders ys).length (blockData ys).length := by
    rcases r with ⟨x,y,b,c,h,a,p,q,j,k⟩
    constructor <;> first
      | exact (vreg _ (.inr (by decide)) (by decide)).trans x
      | exact (vreg _ (.inr (by decide)) (by decide)).trans y
      | exact (vreg _ (.inr (by decide)) (by decide)).trans b
      | exact (vreg _ (.inr (by decide)) (by decide)).trans c
      | exact (vreg _ (.inr (by decide)) (by decide)).trans h
      | exact (vreg _ (.inr (by decide)) (by decide)).trans a
      | exact (vreg _ (.inr (by decide)) (by decide)).trans p
      | exact (vreg _ (.inr (by decide)) (by decide)).trans q
      | exact (vreg _ (.inr (by decide)) (by decide)).trans j
      | exact (vreg _ (.inr (by decide)) (by decide)).trans k
  obtain ⟨z,step,atHead,zlive,regs,high,fields,ops,space⟩:=Advance.run P (e+48) head _ _ _ _ _ _ _ _ _ _ _
    v advance vpc vlive rr ((vreg _ (.inl rfl) (by decide)).trans n0) ((vreg _ (.inl rfl) (by decide)).trans n2)
      ((vreg _ (.inr (by decide)) (by decide)).trans wd)
  have newWin:=win.drop nfit sfit
  have vl : Layers v w (h+4) (a+2*(g.natDegree+1)) book rest (ys++more) :=
    ⟨l'.bookH,l'.bookA,Tables.drop l'.bands,l'.output⟩
  refine ⟨_,z,ran.trans step,atHead,zlive,by rwa [hn,hf],?_,newWin,?_,ops.trans op,?_⟩
  · refine ⟨fun i hi=>(high _ (by unfold Tag.heldH Berlekamp.SfdTransfer.archiveNat;omega)).trans (vl.bookH i hi),
      fun i hi=>(congrFun fields _).trans (vl.bookA i hi),Tables.move vl.bands ?_ (fun i _=>congrFun fields _),
      Tables.move vl.output ?_ (fun i _=>congrFun fields _)⟩
    · intro i hi;have base:=win.hbase; unfold bandsH at base;exact high _ (by omega)
    · intro i hi;exact high _ (by unfold yieldH;omega)
  · intro i;exact (congrFun fields _).trans (frF _ (by unfold yieldA;omega))
  · rw [space];exact room.trans (max_le_max_left _ (by omega))

end ANTLocal.Ch20.CantorZassenhaus.Agenda
