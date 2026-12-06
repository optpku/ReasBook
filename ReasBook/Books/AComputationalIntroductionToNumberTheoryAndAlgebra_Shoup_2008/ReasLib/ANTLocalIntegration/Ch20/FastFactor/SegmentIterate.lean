/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentLoop
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.CallerSave
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp

def afterSegments (k : SegmentKind) (e : ℕ) := loopEnd k (e+8)+21
def iterateSegmentsCode (k : SegmentKind) (e : ℕ) : Program :=
  reverseBitsCode e ++ (segmentLoopCode k (e+8) ++
    (bankCopyCode (loopEnd k (e+8)) 788 18 ++ controlCode restoreRegs))

theorem segmentLoop_length (k : SegmentKind) (e : ℕ) :
    (segmentLoopCode k e).length=7+2*cycleLength k := by
  simp only [segmentLoopCode,List.length_append,List.length_cons,List.length_nil,digitCode_length]
  have h : (controlCode bitPorts).length=4 := rfl
  rw [h];omega

theorem afterSegments_eq (k : SegmentKind) (e : ℕ) :
    afterSegments k e=e+(36+2*cycleLength k) := by unfold afterSegments loopEnd digitEnd;omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem iterate_segments_run {F : Type*} [Field F] [Fintype F] (kind : SegmentKind)
    (P : Program) (I : FieldRAM.Input F) (t e src p h k : ℕ) (f a : F[X])
    (one cur : F[X] × F[X]) (origin s : State F) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (st : SegmentLoopAt s e src p h f one cur) (backup : CallerBackup origin s)
    (index : s.naturals 799=k) (start : s.naturals 800=1) (two : s.naturals 801=2)
    (h1 : kind.Represents f (AdjoinRoot.mk f a) 1 one) (h0 : kind.Represents f (AdjoinRoot.mk f a) 0 cur)
    (loc : Placed P e (iterateSegmentsCode kind e))
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s) :
    ∃ ticks out, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentResult z (afterSegments kind e) f out.2 ∧ kind.Represents f (AdjoinRoot.mk f a) k out ∧
             (∀ i∈savedCallerRegs, z.naturals i=origin.naturals i) ∧
             (∀ i, 10000 ≤ i → z.naturals i=s.naturals i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i < src → z.fields i=s.fields i) ∧
             z.fieldOps ≤ s.fieldOps+k.size*(2*cycleFee kind f.natDegree h) ∧
             z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)+1) := by
  let d := f.natDegree
  let w := h*h
  let l := loopEnd kind (e+8)
  let raw := RandomFieldRAM.deterministicCode P
  have ll : e+8+(segmentLoopCode kind (e+8)).length=l := by
    rw [segmentLoop_length];dsimp [l,loopEnd,digitEnd];omega
  obtain ⟨rev,rest⟩ := placed_append loc
  obtain ⟨loop,rest⟩ := placed_append rest
  have len : (reverseBitsCode e).length=8 := rfl
  rw [len,ll] at rest
  obtain ⟨load,restore⟩ := placed_append rest
  obtain ⟨n,u,front,pcU,liveU,number,regsU,fieldsU,feeU,spaceU⟩ :=
    reverse_bits_run P e k [] s rev st.base.pc st.base.live index start two st.base.zero
  have keepU (i) (hi : i ≤ 790 ∨ 810 ≤ i ∨ i=801) : u.naturals i=s.naturals i :=
    regsU i (by omega) (by omega) (by omega) (by omega) (by omega)
  have stU := st.transport pcU liveU fieldsU (fun i hi => keepU i (.inl hi))
  have atU := RadicalProduct.advance_path I front entry
  obtain ⟨m,out,stV,semantic,_,gapV,natV,feeV,spaceV⟩ :=
    segment_loop_run kind P I (t+n) (e+8) src p h 0 k.bits.reverse f (AdjoinRoot.mk f a) one cur
      hm hd fits hs sep u atU stU (by simpa only [List.append_nil] using number) ((keepU _ (by decide)).trans two)
      h1 h0 loop
  let v := FieldRAM.run raw I (t+n+m)
  obtain ⟨y,move,pcY,goY,ny,coeff,far,feeY,spaceY⟩ :=
    bank_copy P l 788 18 (p+7*w) (3*d+1) d v load stV.base.pc stV.base.live
      stV.layout.cur₂ stV.base.ctrl.accumulator (by decide) stV.base.ctrl.width stV.base.zero stV.base.one
      (.inr (by dsimp only [d,w] at *;omega))
  let z := controlState restoreRegs y
  have done_ : DetPath P y z 12 := control_run P (l+9) _ y restore pcY goY
  have exit := RadicalProduct.advance_path I (move.trans done_) (t:=t+n+m) rfl
  have before (i) (hi : 810 ≤ i) : y.naturals i=s.naturals i :=
    (ny i (by change i ≠ 240;omega) (by change i ≠ 241;omega) (by change i ≠ 242;omega)).trans
      ((natV i hi).trans (keepU i (.inr (.inl hi))))
  have by_ : CallerBackup origin y := backup.keep before
  have yz : y.naturals ctlZero=0 := (ny _ (by decide) (by decide) (by decide)).trans stV.base.zero
  obtain ⟨restored,other⟩ := caller_restore origin y yz by_
  have regZ (i) (ok : i∉savedCallerRegs ∧ PreservedBankReg i) : z.naturals i=v.naturals i :=
    (other i ok.1).trans (ny i ok.2.1 ok.2.2.1 ok.2.2.2)
  have rf := controlledState_frame restoreRegs y
  refine ⟨n+m+(3+(6*d+1)+12),out,?_⟩;dsimp only
  rw [show t+(n+m+(3+(6*d+1)+12))=t+n+m+(3+(6*d+1)+12) by omega,exit]
  refine ⟨⟨rf.1.trans (by change y.pc+12=l+21;omega),rf.2.1.trans goY,?_,
    (regZ _ (by decide)).trans stV.base.zero,(regZ _ (by decide)).trans stV.base.one,?_,?_,?_⟩,
    by simpa only [readBits_nat] using semantic,restored,?_,?_,?_,?_⟩
  · constructor
    all_goals rw [regZ _ (by decide)]
    all_goals first | exact stV.base.ctrl.width | exact stV.base.ctrl.accumulator | exact stV.base.ctrl.work |
      exact stV.base.ctrl.scratch | exact stV.base.ctrl.generator | exact stV.base.ctrl.product
  · intro j hj;exact (congrFun rf.2.2.1 _).trans ((coeff j hj).trans (stV.rows.curY j hj))
  · intro j hj;change j < d at hj
    exact (congrFun rf.2.2.1 _).trans ((far j (.inl (by omega))).trans (stV.base.modulus j hj))
  · intro j hj;change j < 2*d at hj
    exact (congrFun rf.2.2.1 _).trans ((far _ (.inr (by change 3*d+1+d ≤ 6*d+1+j;omega))).trans (stV.base.clear j hj))
  · intro i hi;exact (other i (by simp [savedCallerRegs];omega)).trans (before i (by omega))
  · intro i hi lt
    exact (congrFun rf.2.2.1 _).trans ((far i (.inr (by dsimp only [d] at *;omega))).trans
      ((gapV i hi lt).trans (congrFun fieldsU i)))
  · rw [rf.2.2.2.1,feeY]
    simpa only [List.length_reverse,←Nat.size_eq_bits_len,feeU] using feeV
  · rw [rf.2.2.2.2]
    change v.fieldSpace ≤ max u.fieldSpace (p+8*w+1) at spaceV
    exact spaceY.trans (by dsimp only [d,w] at *;omega)

end ANTLocal.Ch20.FastFactor
end
