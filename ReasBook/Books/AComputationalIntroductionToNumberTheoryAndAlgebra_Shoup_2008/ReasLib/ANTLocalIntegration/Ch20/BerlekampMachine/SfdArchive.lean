/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdHeaders
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdFieldTransfer
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.SfdTransfer
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def archiveField (w : ℕ) := 32769+32768*w
def sourcePorts : List NatCommand := [.constant ctlZero 0,.constant ctlOne 1,
  .constant SfdFieldTransfer.stepReg 2,.constant moveSrc 0,.constant 33 32768,.add 35 9 ctlZero,.mul 35 33 35,
  .constant moveDst 32769,.add moveDst moveDst 35,.add moveCount 13 ctlZero]
def archiveCode (e : ℕ) : Program := headers e ++ controlCode sourcePorts ++
  deterministic (SfdFieldTransfer.strideCode (e+45))

structure ArchiveReady {F : Type*} (s z : State F) (e w r span : ℕ) : Prop where
  pc : z.pc=e+51
  live : z.status=.running
  q : z.naturals 7=s.naturals 7
  width : z.naturals 9=w
  savedCount : z.naturals 11=r
  savedSpan : z.naturals 13=span
  countSlot : z.naturals 800=r
  widthSlot : z.naturals 802=w
  table : ∀ i<r,z.naturals (804+2*i)=s.naturals (4+4*i)
  archive : ∀ i<2*r,z.naturals (archiveNat w+2*i)=s.naturals (4+2*i)
  src : ∀ i<span,z.fields (2*i)=s.fields (2*i)
  fieldArchive : ∀ i<span,z.fields (archiveField w+2*i)=s.fields (2*i)
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace≤max s.fieldSpace (archiveField w+2*span)

private def sourceTouched (i : ℕ) : Prop :=
  i=ctlZero ∨ i=ctlOne ∨ i=SfdFieldTransfer.stepReg ∨ i=moveSrc ∨ i=33 ∨ i=35 ∨ i=moveDst ∨ i=moveCount

private theorem source_frame {F : Type*} (s : State F) (i : ℕ) (free : ¬sourceTouched i) :
    (controlState sourcePorts s).naturals i=s.naturals i := by
  simp only [sourceTouched,not_or] at free
  rcases free with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  simp [sourcePorts,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
    h0,h1,h2,h3,h4,h5,h6,h7]

/-- Archive the exact SFD headers and coefficients into odd cells, ready for a
second computation on even memory. No coefficient is charged or recomputed. -/
theorem archive_run {F : Type*} [Field F] (P : Program) (e w r span : ℕ) (s : State F)
    (loc : Placed P e (archiveCode e)) (pc : s.pc=e) (go : s.status=.running)
    (sw : s.naturals 9=w) (sr : s.naturals 0=2*r) (sf : s.naturals 2=span)
    (fits : r≤w) (widths : span≤2*w) :
    ∃ n z, DetPath P s z n ∧ ArchiveReady s z e w r span := by
  obtain ⟨head,rest⟩ := placed_append (xs:=headers e)
    (ys:=controlCode sourcePorts ++ deterministic (SfdFieldTransfer.strideCode (e+45)))
    (by simpa only [archiveCode,List.append_assoc] using loc)
  obtain ⟨prepare,copy⟩ := placed_append rest
  change Placed P (e+35) _ at prepare
  change Placed P (e+45) _ at copy
  obtain ⟨n,t,first,done⟩ := headers_run P e w r span s head pc go sw sr sf fits
  let u := controlState sourcePorts t
  have put := control_run P (e+35) sourcePorts t prepare done.pc done.live
  have run : MoveAt u (e+45) 0 (archiveField w) span := by
    refine ⟨?_,done.live,?_,?_,?_,?_,?_⟩ <;>
      simp [u,sourcePorts,controlState,NatCommand.apply,NatCommand.effect,ctlZero,ctlOne,
        SfdFieldTransfer.stepReg,moveSrc,moveDst,moveCount,done.pc,done.width,done.savedSpan,archiveField]
  have twice : u.naturals SfdFieldTransfer.stepReg=2 := by rfl
  have gap : 2*span≤archiveField w := by dsimp [archiveField]; nlinarith [Nat.le_mul_self w]
  obtain ⟨z,last,endAt,frame,op,extent,arch,away⟩ := SfdFieldTransfer.stride_run P
    (e+45) 0 (archiveField w) span u copy run twice (.inl (by omega))
  have kept (i : ℕ) (free : ¬sourceTouched i) : z.naturals i=t.naturals i := by
    obtain ⟨_,_,_,iS,_,_,iD,iN⟩ := (show i≠ctlZero ∧ i≠ctlOne ∧ i≠SfdFieldTransfer.stepReg ∧
      i≠moveSrc ∧ i≠33 ∧ i≠35 ∧ i≠moveDst ∧ i≠moveCount by simpa only [sourceTouched,not_or] using free)
    exact (frame i iS iD iN).trans (source_frame t i free)
  refine ⟨_,z,first.trans (put.trans last),endAt.pc,endAt.running,
    (kept 7 (by unfold sourceTouched;decide)).trans done.q,
    (kept 9 (by unfold sourceTouched;decide)).trans done.width,
    (kept 11 (by unfold sourceTouched;decide)).trans done.savedCount,
    (kept 13 (by unfold sourceTouched;decide)).trans done.savedSpan,
    (kept 800 (by unfold sourceTouched;decide)).trans done.countSlot,
    (kept 802 (by unfold sourceTouched;decide)).trans done.widthSlot,?_,?_,?_,?_,op.trans done.ops,?_⟩
  · intro i hi
    exact (kept _ (by simp [sourceTouched,ctlZero,ctlOne,SfdFieldTransfer.stepReg,moveSrc,moveDst,moveCount];omega)).trans
      (done.table i hi)
  · intro i hi
    exact (kept _ (by simp [sourceTouched,archiveNat,ctlZero,ctlOne,SfdFieldTransfer.stepReg,moveSrc,moveDst,moveCount];omega)).trans
      (done.archive i hi)
  · intro i hi
    exact (away (2*i) (.inl (by omega))).trans (congrFun done.fields _)
  · intro i hi
    simpa only [Nat.zero_add] using (arch i hi).trans (congrFun done.fields (0+2*i))
  · change z.fieldSpace≤max t.fieldSpace (max (0+2*span) (archiveField w+2*span)) at extent
    rw [done.space] at extent
    exact extent.trans (by omega)

end ANTLocal.Ch20.Berlekamp.SfdTransfer
end
