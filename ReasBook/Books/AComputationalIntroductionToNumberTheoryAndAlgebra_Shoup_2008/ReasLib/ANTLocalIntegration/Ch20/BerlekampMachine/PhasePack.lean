/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseWidths
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseStridedCopy
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine

def basisPorts : List NatCommand :=
  [.constant ctlZero 0,.constant ctlOne 1,.copy degreeWidthReg 9,.copy fieldCardReg 7,
    .copy basisCountReg 4,.copy widthsBaseReg 1,.constant basisDataReg 512,
    .mul basisDataReg basisDataReg degreeWidthReg,.mul basisDataReg basisDataReg degreeWidthReg,
    .add inputSpanReg 9 2,.constant sampleBaseReg 80,.mul sampleBaseReg sampleBaseReg degreeWidthReg,
    .constant drawBaseReg 82,.mul drawBaseReg drawBaseReg degreeWidthReg,
    .constant scalarTempReg 83,.mul scalarTempReg scalarTempReg degreeWidthReg,
    .constant moveSrc 0,.add moveDst basisDataReg degreeWidthReg,.copy moveCount 2,.constant stepReg 2]

def supplyPorts : List NatCommand :=
  [.add moveSrc 15 15,.add moveSrc moveSrc ctlOne,.constant moveDst 0,.copy moveCount degreeWidthReg]

def packCode (e : ℕ) : Program :=
  controlCode basisPorts ++ (deterministic (strideCode (e+20)) ++ (controlCode supplyPorts ++
    (deterministic (strideCode (e+30)) ++ [det (.jump 85)])))

private theorem basis_get {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (i : Fin r) (j : ℕ) (hj : j<rowWidth g i) :
    ∃ h : rowOffset g 0 i+j < (basisFields g).length,
      (basisFields g)[rowOffset g 0 i+j]=(g i).coeff j := by
  have less := rowOffset_mono g 0 (show i.val+1≤r by omega)
  rw [rowOffset_succ,←basisFields_length] at less
  have inside : rowOffset g 0 i+j < (basisFields g).length := by omega
  refine ⟨inside,?_⟩
  have val := initial_basis_coeff f g i j hj
  change (polynomialCoefficients f++basisFields g)[rowOffset g (f.natDegree+1) i+j]?.getD 0=_ at val
  have idx : rowOffset g (f.natDegree+1) i+j=(polynomialCoefficients f).length+(rowOffset g 0 i+j) := by
    simp only [rowOffset,polynomialCoefficients,List.length_ofFn,Nat.zero_add,Nat.add_assoc]
  rw [idx,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside,
    Option.getD_some] at val
  exact val

private structure PortsAt {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (z : State F) (e : ℕ) : Prop where
  move : MoveAt z (e+20) 0 (archivedFieldBase (f.natDegree+1)+(f.natDegree+1)) (basisFields g).length
  two : z.naturals stepReg=2
  source : z.naturals 15=privateBase (f.natDegree+1)
  width : z.naturals degreeWidthReg=f.natDegree+1
  card : z.naturals fieldCardReg=Fintype.card F
  rank : z.naturals basisCountReg=r
  widthsBase : z.naturals widthsBaseReg=archivedWidthBase (f.natDegree+1) r
  basisBase : z.naturals basisDataReg=archivedFieldBase (f.natDegree+1)
  span : z.naturals inputSpanReg=rowOffset g (f.natDegree+1) r
  sample : z.naturals sampleBaseReg=sampleBase (f.natDegree+1)
  draw : z.naturals drawBaseReg=drawBase (f.natDegree+1)
  temp : z.naturals scalarTempReg=scalarTemp (f.natDegree+1)
  widths : ∀ i < r, z.naturals (archivedWidthBase (f.natDegree+1) r+i)=rowWidth g i

private theorem ports_ready {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (e : ℕ) (s : State F) (h : WidthsAt f g s e r) : PortsAt f g (controlState basisPorts s) e := by
  have span : f.natDegree+1+(basisFields g).length=rowOffset g (f.natDegree+1) r := by
    simp [basisFields_length,rowOffset]
  constructor
  · constructor <;> simp [controlState,basisPorts,NatCommand.apply,NatCommand.effect,NatCommand.copy,
      h.atPc,h.live,h.width,h.span,archivedFieldBase,moveSrc,moveDst,moveCount,ctlOne,ctlZero,degreeWidthReg,
      fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,sampleBaseReg,drawBaseReg,scalarTempReg,stepReg]
  all_goals try simp [controlState,basisPorts,NatCommand.apply,NatCommand.effect,NatCommand.copy,
      h.width,h.fieldCard,h.rank,h.base,h.span,h.origin,archivedFieldBase,sampleBase,drawBase,scalarTemp,span,
      moveSrc,moveDst,moveCount,ctlOne,ctlZero,degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,
      basisDataReg,inputSpanReg,sampleBaseReg,drawBaseReg,scalarTempReg,stepReg]
  intro i hi
  have high : 400 ≤ archivedWidthBase (f.natDegree+1) r+i := by unfold archivedWidthBase;omega
  simp (disch := omega) [controlState,basisPorts,NatCommand.apply,NatCommand.effect,NatCommand.copy,Function.update_of_ne,
    moveSrc,moveDst,moveCount,ctlOne,ctlZero,degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,
    inputSpanReg,sampleBaseReg,drawBaseReg,scalarTempReg,stepReg,h.saved i hi]

theorem pack_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (P : Program) (e : ℕ) (s : State F) (ready : WidthsAt f g s e r)
    (supplied : ∀ i, i<f.natDegree+1 → s.fields (oddCell (privateBase (f.natDegree+1)+i))=f.coeff i)
    (generated : ∀ i (hi : i<(basisFields g).length), s.fields (evenCell i)=(basisFields g)[i])
    (spanBound : rowOffset g (f.natDegree+1) r ≤ (f.natDegree+1)^2)
    (enough : s.fieldSpace ≤ 68*(f.natDegree+1)^2) (loc : Placed P e (packCode e)) :
    ∃ n z, DetPath P s z n ∧ z.pc=85 ∧ z.status=.running ∧ BasisStored f g z ∧
      (∀ i < f.natDegree+1,z.fields i=f.coeff i) ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ 513*(f.natDegree+1)^2 := by
  let W := f.natDegree+1
  let A := privateBase W
  let D := archivedFieldBase W
  let L := (basisFields g).length
  have sum : W+L=rowOffset g W r := by simp [L,basisFields_length,rowOffset]
  have wl : W+L ≤ W^2 := by rw [sum];exact spanBound
  have Wpos : 0<W := by dsimp [W];omega
  have WW : W ≤ W^2 := by nlinarith only [Nat.mul_le_mul_left W Wpos]
  have aa : A ≤ W^2+W := by dsimp [A,privateBase];exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _
  have dd : D=512*W^2 := by dsimp [D,archivedFieldBase];ring
  obtain ⟨prep,rest⟩ := placed_append loc
  obtain ⟨scatter,rest⟩ := placed_append rest
  obtain ⟨supply,rest⟩ := placed_append rest
  obtain ⟨gather,tail⟩ := placed_append rest
  let a := controlState basisPorts s
  have start : DetPath P s a 20 := control_run P e _ s prep ready.atPc ready.live
  have ar := ports_ready f g e s ready
  obtain ⟨b,copy,atB,keep,cost,space,data,frame⟩ := stride_run P (e+20) 0 (D+W) L a
    scatter ar.move ar.two (.inl (by omega))
  have saveAt (i : ℕ) (hi : i<W) : b.fields (oddCell (A+i))=f.coeff i :=
    (frame _ (.inl (by dsimp only [oddCell];omega))).trans (supplied i hi)
  have newAt (i : Fin r) (j : ℕ) (hi : j<rowWidth g i) :
      b.fields (D+rowOffset g W i+j)=(g i).coeff j := by
    obtain ⟨inside,value⟩ := basis_get f g i j hi
    have get := data (rowOffset g 0 i+j) inside
    have idx : D+W+(rowOffset g 0 i+j)=D+rowOffset g W i+j := by simp [rowOffset];omega
    rw [idx,Nat.zero_add] at get
    exact get.trans ((generated _ inside).trans value)
  let t := controlState supplyPorts b
  have next : DetPath P b t 4 := control_run P (e+26) _ b supply atB.pc atB.running
  have origin := (keep 15 (by decide) (by decide) (by decide)).trans ar.source
  have width := (keep degreeWidthReg (by decide) (by decide) (by decide)).trans ar.width
  have two := (keep stepReg (by decide) (by decide) (by decide)).trans ar.two
  have prepT : MoveAt t (e+30) (oddCell A) 0 W := by
    constructor <;> simp [t,supplyPorts,controlState,NatCommand.apply,NatCommand.effect,NatCommand.copy,
      atB.pc,atB.zero,atB.one,atB.running,origin,width,oddCell,W,A,Nat.add_assoc,moveSrc,moveDst,moveCount,
      ctlZero,ctlOne,degreeWidthReg] <;> omega
  have tt : t.naturals stepReg=2 := two
  obtain ⟨z,gath,atZ,keep',cost',space',original,stable⟩ := stride_run P (e+30) (oddCell A) 0 W t
    gather prepT tt (.inr (by dsimp [oddCell,A,privateBase];omega))
  have back : P[e+36]?=some (det (.jump 85)) := tail 0 (by simp)
  have stop := jump_run P z back atZ.pc atZ.running
  have protect (i : ℕ) (x : i≠moveSrc) (y : i≠moveDst) (w : i≠moveCount) :
      z.naturals i=a.naturals i := by
    rw [keep' i x y w]
    change (controlState supplyPorts b).naturals i=_
    simpa [controlState,supplyPorts,NatCommand.apply,NatCommand.copy,NatCommand.effect,x,y,w] using keep i x y w
  refine ⟨_,_,start.trans (copy.trans (next.trans (gath.trans stop))),rfl,atZ.running,
    ⟨(protect _ (by decide) (by decide) (by decide)).trans ar.width,
     (protect _ (by decide) (by decide) (by decide)).trans ar.card,
     (protect _ (by decide) (by decide) (by decide)).trans ar.rank,
     (protect _ (by decide) (by decide) (by decide)).trans ar.widthsBase,
     (protect _ (by decide) (by decide) (by decide)).trans ar.basisBase,
     (protect _ (by decide) (by decide) (by decide)).trans ar.span,
     (protect _ (by decide) (by decide) (by decide)).trans ar.sample,
     (protect _ (by decide) (by decide) (by decide)).trans ar.draw,
     (protect _ (by decide) (by decide) (by decide)).trans ar.temp,
     atZ.zero,atZ.one,?_,?_⟩,?_,cost'.trans cost,?_⟩
  · intro i hi
    have high : 400 ≤ archivedWidthBase W r+i := by dsimp [archivedWidthBase,W];omega
    exact (protect (archivedWidthBase W r+i) (by dsimp [moveSrc];omega) (by dsimp [moveDst];omega)
      (by dsimp [moveCount];omega)).trans (ar.widths i hi)
  · intro i j hi
    exact (stable (D+rowOffset g W i+j) (.inr (by omega))).trans (newAt i j hi)
  · intro i hi
    have got := original i hi
    have idx : oddCell A+2*i=oddCell (A+i) := by unfold oddCell;omega
    rw [idx,Nat.zero_add] at got
    exact got.trans (saveAt i hi)
  · change z.fieldSpace ≤ 513*W^2
    change b.fieldSpace ≤ max s.fieldSpace (max (0+2*L) (D+W+L)) at space
    change z.fieldSpace ≤ max b.fieldSpace (max (oddCell A+2*W) (0+W)) at space'
    change s.fieldSpace ≤ 68*W^2 at enough
    dsimp only [oddCell] at space'
    omega

end ANTLocal.Ch20.Berlekamp.Handoff
end
