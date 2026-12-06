/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdNaturalTransfer
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.SfdTransfer
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def archiveNat (w : ℕ) := 2049+8*w

def savePorts : List NatCommand := [.constant zeroR 0,.constant oneR 1,.constant twoR 2,.constant strideR 2,
  .constant srcR 4,.constant 33 8,.mul 33 33 9,.constant 35 2049,.add dstR 35 33,
  .add cntR 0 zeroR,.div 11 0 twoR,.add 13 2 zeroR]

def widthPorts : List NatCommand := [.constant 33 8,.mul 33 33 9,.constant 35 2049,.add srcR 35 33,
  .constant strideR 4,.constant dstR 804,.add cntR 11 zeroR]

def headerPorts : List NatCommand := [.add 800 11 zeroR,.add 802 9 zeroR]

def headers (e : ℕ) : Program := controlCode savePorts ++ nCopy (e+12) ++ controlCode widthPorts ++
  nCopy (e+26) ++ controlCode headerPorts

structure SavedHeaders {F : Type*} (s z : State F) (e w r span : ℕ) : Prop where
  pc : z.pc=e+35
  live : z.status=.running
  q : z.naturals 7=s.naturals 7
  width : z.naturals 9=w
  savedCount : z.naturals 11=r
  savedSpan : z.naturals 13=span
  countSlot : z.naturals 800=r
  widthSlot : z.naturals 802=w
  table : ∀ i<r,z.naturals (804+2*i)=s.naturals (4+4*i)
  archive : ∀ i<2*r,z.naturals (archiveNat w+2*i)=s.naturals (4+2*i)
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace=s.fieldSpace

private def saveTouched (i : ℕ) : Prop :=
  i=11 ∨ i=13 ∨ i=17 ∨ i=19 ∨ i=21 ∨ i=23 ∨ i=25 ∨ i=27 ∨ i=29 ∨ i=33 ∨ i=35
private def widthTouched (i : ℕ) : Prop := i=17 ∨ i=19 ∨ i=21 ∨ i=23 ∨ i=33 ∨ i=35

private theorem save_frame {F : Type*} (s : State F) (h : ℕ) (away : ¬saveTouched h) :
    (controlState savePorts s).naturals h=s.naturals h := by
  simp only [saveTouched,not_or] at away
  rcases away with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  simp [savePorts,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
    srcR,dstR,cntR,strideR,twoR,oneR,zeroR,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

private theorem width_frame {F : Type*} (s : State F) (h : ℕ) (away : ¬widthTouched h) :
    (controlState widthPorts s).naturals h=s.naturals h := by
  simp only [widthTouched,not_or] at away
  rcases away with ⟨h0,h1,h2,h3,h4,h5⟩
  simp [widthPorts,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
    srcR,dstR,cntR,strideR,h0,h1,h2,h3,h4,h5]

private theorem header_frame {F : Type*} (s : State F) (h : ℕ) (a : h≠800) (b : h≠802) :
    (controlState headerPorts s).naturals h=s.naturals h := by
  simp [headerPorts,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b]

/-- Backup all pairs of SFD widths/multiplicities before reusing the original
natural memory. Build the radical program's contiguous width table from those
protected entries and preserve every coefficient and the cumulative charge. -/
theorem headers_run {F : Type*} [Field F] (P : Program) (e w r span : ℕ) (s : State F)
    (loc : Placed P e (headers e)) (pc : s.pc=e) (go : s.status=.running)
    (sw : s.naturals 9=w) (sr : s.naturals 0=2*r) (sf : s.naturals 2=span)
    (fits : r≤w) :
    ∃ n z, DetPath P s z n ∧ SavedHeaders s z e w r span := by
  obtain ⟨init,rest⟩ := placed_append (xs:=controlCode savePorts)
    (ys:=nCopy (e+12) ++ controlCode widthPorts ++ nCopy (e+26) ++ controlCode headerPorts)
    (by simpa only [headers,List.append_assoc] using loc)
  obtain ⟨save,rest⟩ := placed_append (xs:=nCopy (e+12)) (ys:=controlCode widthPorts ++ nCopy (e+26) ++
    controlCode headerPorts) (by simpa only [List.append_assoc] using rest)
  obtain ⟨mid,rest⟩ := placed_append (xs:=controlCode widthPorts) (ys:=nCopy (e+26) ++ controlCode headerPorts)
    (by simpa only [List.append_assoc] using rest)
  obtain ⟨copy,last⟩ := placed_append rest
  change Placed P (e+12) _ at save
  change Placed P (e+19) _ at mid
  change Placed P (e+26) _ at copy
  change Placed P (e+33) _ at last
  let u := controlState savePorts s
  have build := control_run P e savePorts s init pc go
  have setup : Walk u (e+12) 4 (archiveNat w) (2*r) 2 := by
    refine ⟨?_,go,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [u,savePorts,controlState,NatCommand.apply,NatCommand.effect,srcR,dstR,cntR,strideR,
        twoR,oneR,zeroR,pc,sw,sr,archiveNat]
  have ur : u.naturals 11=r := by
    simp [u,savePorts,controlState,NatCommand.apply,NatCommand.effect,srcR,dstR,cntR,strideR,
      twoR,oneR,zeroR,sr,Nat.mul_div_cancel_left]
  have uf : u.naturals 13=span := by
    simp [u,savePorts,controlState,NatCommand.apply,NatCommand.effect,srcR,dstR,cntR,strideR,
      twoR,oneR,zeroR,sf]
  have big : 32≤archiveNat w := by dsimp [archiveNat];omega
  obtain ⟨v,sp,vAt,stored,kept,vf,vo,vs⟩ := natural_copy P (e+12) 4 (archiveNat w) (2*r) 2 u save setup
    big (fun j hj => by simp [ports,srcR,dstR,cntR,tempR];omega)
    (fun i hi j hj => by dsimp [archiveNat];omega)
  have low (i : ℕ) (small : i<32) (away : ¬ports i) : v.naturals i=u.naturals i :=
    kept i away (by intro j hj;omega)
  have vW : v.naturals 9=w := (low 9 (by decide) (by unfold ports;decide)).trans
    ((save_frame s 9 (by unfold saveTouched;decide)).trans sw)
  have vR : v.naturals 11=r := (low 11 (by decide) (by unfold ports;decide)).trans ur
  have vS : v.naturals 13=span := (low 13 (by decide) (by unfold ports;decide)).trans uf
  let x := controlState widthPorts v
  have middle := control_run P (e+19) widthPorts v mid vAt.pc vAt.live
  have xAt : Walk x (e+26) (archiveNat w) 804 r 4 := by
    refine ⟨?_,vAt.live,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [x,widthPorts,controlState,NatCommand.apply,NatCommand.effect,srcR,dstR,cntR,strideR,
        twoR,oneR,zeroR,vW,vR,vAt.zero,vAt.one,vAt.two,vAt.pc,archiveNat]
  obtain ⟨y,cp,yAt,table,still,yf,yo,ys⟩ := natural_copy P (e+26) (archiveNat w) 804 r 4 x copy xAt
    (by decide) (fun j hj => by simp [ports,srcR,dstR,cntR,tempR];omega)
    (fun i hi j hj => by dsimp [archiveNat];omega)
  have ylow (i : ℕ) (small : i<17) : y.naturals i=v.naturals i :=
    (still i (by simp [ports,srcR,dstR,cntR,tempR];omega) (by omega)).trans
      (width_frame _ _ (by simp [widthTouched];omega))
  have yW := (ylow 9 (by decide)).trans vW
  have yR := (ylow 11 (by decide)).trans vR
  let z := controlState headerPorts y
  have finish := control_run P (e+33) headerPorts y last yAt.pc yAt.live
  have raw (i) (hi : i<2*r) : x.naturals (archiveNat w+2*i)=s.naturals (4+2*i) := by
    rw [width_frame v _ (by simp [widthTouched,archiveNat];omega),stored i hi,save_frame s _
      (by simp [saveTouched];omega)]
  refine ⟨_,z,build.trans (sp.trans (middle.trans (cp.trans finish))),?_,yAt.live,?_,?_,?_,?_,?_,?_,?_,?_,
    yf.trans vf,yo.trans vo,ys.trans vs⟩
  · change y.pc+1+1=e+35;rw [yAt.pc]
  · exact (header_frame y 7 (by decide) (by decide)).trans ((ylow 7 (by decide)).trans
      ((low 7 (by decide) (by unfold ports;decide)).trans (save_frame s 7 (by unfold saveTouched;decide))))
  · exact (header_frame y 9 (by decide) (by decide)).trans yW
  · exact (header_frame y 11 (by decide) (by decide)).trans yR
  · exact (header_frame y 13 (by decide) (by decide)).trans ((ylow 13 (by decide)).trans vS)
  · simp [z,headerPorts,controlState,NatCommand.apply,NatCommand.effect,yR,yAt.zero]
  · simp [z,headerPorts,controlState,NatCommand.apply,NatCommand.effect,yW,yAt.zero]
  · intro i hi
    rw [header_frame y _ (by omega) (by omega),table i hi]
    simpa only [show 4*i=2*(2*i) by omega] using raw (2*i) (by omega)
  · intro i hi
    rw [header_frame y _ (by dsimp [archiveNat];omega) (by dsimp [archiveNat];omega)]
    apply (still _ (by simp [ports,srcR,dstR,cntR,tempR];omega) _).trans (raw _ hi)
    intro j hj
    dsimp [archiveNat];omega

end ANTLocal.Ch20.Berlekamp.SfdTransfer
end
