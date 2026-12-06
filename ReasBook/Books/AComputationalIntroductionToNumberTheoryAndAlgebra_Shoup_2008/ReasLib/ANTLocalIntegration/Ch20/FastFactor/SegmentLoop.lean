/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentDigit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentBits
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine

def bitPorts : List NatCommand :=
  [.div 802 800 801,.add 803 802 802,.sub 804 800 803,.copy 800 802]

def loopEnd (k : SegmentKind) (e : ℕ) := digitEnd k (e+5)+1

def segmentLoopCode (k : SegmentKind) (e : ℕ) : Program :=
  [det (.branchNatEq 800 ctlOne (loopEnd k e) (e+1))] ++
    (controlCode bitPorts ++ (digitCode k (e+5) ++ [det (.jump e)]))

set_option maxRecDepth 8192 in
theorem segment_loop_run {F : Type*} [Field F] [Fintype F] (k : SegmentKind)
    (P : Program) (I : FieldRAM.Input F) (t e src p h n : ℕ) (bs : List Bool)
    (f : F[X]) (a : AdjoinRoot f) (one cur : F[X] × F[X]) (hm : f.Monic) (hd : 0 < f.natDegree)
    (fits : f.natDegree ≤ h*h) (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (s : State F) (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t=s)
    (st : SegmentLoopAt s e src p h f one cur) (bits : s.naturals 800=encodedBits bs)
    (two : s.naturals 801=2) (h1 : k.Represents f a 1 one) (hn : k.Represents f a n cur)
    (loc : Placed P e (segmentLoopCode k e)) :
    ∃ ticks out, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             SegmentLoopAt z (loopEnd k e) src p h f one out ∧ k.Represents f a (readBits n bs) out ∧
             (∀ i, p+8*(h*h) < i → z.fields i=s.fields i) ∧
             (∀ i, 9*f.natDegree+3 ≤ i → i<src → z.fields i=s.fields i) ∧
             (∀ i, 810 ≤ i → z.naturals i=s.naturals i) ∧
             z.fieldOps ≤ s.fieldOps+bs.length*(2*cycleFee k f.natDegree h) ∧
             z.fieldSpace ≤ max s.fieldSpace (p+8*(h*h)+1) := by
  let raw := RandomFieldRAM.deterministicCode P
  obtain ⟨head,rest⟩ := placed_append loc
  obtain ⟨ports,rest⟩ := placed_append rest
  obtain ⟨digit,last⟩ := placed_append rest
  have guard : P[e]?=some (det (.branchNatEq 800 ctlOne (loopEnd k e) (e+1))) := by
    simpa only [Nat.add_zero,List.getElem?_cons_zero] using head 0 (by simp)
  have back : P[digitEnd k (e+5)]?=some (det (.jump e)) := by
    have pos : e+5+(digitCode k (e+5)).length=digitEnd k (e+5) := by
      rw [digitCode_length];unfold digitEnd;omega
    rw [←pos]; exact last 0 (by simp)
  induction bs generalizing t n cur s with
  | nil =>
    have br := eq_branch_run P s guard st.base.pc st.base.live
    rw [if_pos (bits.trans st.base.one.symm)] at br
    have outcome := RadicalProduct.advance_path I br entry
    refine ⟨1,cur,?_⟩; dsimp only; rw [outcome]
    exact ⟨st.transport rfl st.base.live rfl (fun _ _ => rfl),hn,fun _ _ => rfl,fun _ _ _ => rfl,
      fun _ _ => rfl,by simp,le_max_left ..⟩
  | cons b bs ih =>
    have br := eq_branch_run P s guard st.base.pc st.base.live
    rw [if_neg (by rw [bits,st.base.one,encodedBits];have := encodedBits_pos bs;omega)] at br
    let v : State F := {s with pc:=e+1}
    let u := controlState bitPorts v
    have pre : DetPath P v u 4 := control_run P _ _ v ports rfl st.base.live
    have atU := RadicalProduct.advance_path I (br.trans pre) entry
    have regs (i) (safe : i≠800 ∧ i≠802 ∧ i≠803 ∧ i≠804) : u.naturals i=s.naturals i := by
      simp [u,v,bitPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
        Function.update_of_ne,safe.1,safe.2.1,safe.2.2.1,safe.2.2.2]
    have ready : SegmentLoopAt u (e+5) src p h f one cur :=
      st.transport (by simp [u,v,bitPorts,controlState,NatCommand.apply,Nat.add_assoc])
        st.base.live rfl (fun i hi => regs i (by omega))
    have flags : u.naturals 800=encodedBits bs ∧ u.naturals 804=b.toNat := by
      simp only [u,v,bitPorts,controlState,List.foldl_cons,List.foldl_nil,NatCommand.copy,
        NatCommand.apply,NatCommand.effect,Function.update_apply,bits,encodedBits,two,st.base.zero]
      cases b <;> simp <;> omega
    obtain ⟨c,x,done_,val,fieldC,gapC,natC,feeC,spaceC⟩ := segment_digit_run k b P I (t+5) (e+5)
      src p h n f a one cur hm hd fits hs sep u atU ready flags.2 h1 hn digit
    let y := FieldRAM.run raw I (t+5+c)
    let v' : State F := {y with pc:=e}
    have jmp : DetPath P y v' 1 := jump_run P y back done_.base.pc done_.base.live
    have atV := RadicalProduct.advance_path I jmp (t:=t+5+c) rfl
    have reset : SegmentLoopAt v' e src p h f one x :=
      done_.transport rfl done_.base.live rfl (fun _ _ => rfl)
    obtain ⟨m,out,result,spec,fieldM,gapM,natM,feeM,spaceM⟩ :=
      ih (t+5+c+1) (2*n+b.toNat) x v' atV reset
        ((natC _ (by decide) (by decide) (by decide)).trans flags.1)
        ((natC _ (by decide) (by decide) (by decide)).trans ((regs _ (by decide)).trans two)) val
    refine ⟨5+c+1+m,out,?_⟩; dsimp only
    rw [show t+(5+c+1+m)=t+5+c+1+m by omega]
    refine ⟨result,spec,?_,?_,?_,?_,?_⟩
    · intro i hi; exact (fieldM i hi).trans (fieldC i hi)
    · exact fun i hi lt => (gapM i hi lt).trans (gapC i hi lt)
    · intro i hi
      exact (natM i hi).trans ((natC i (by omega) (by omega) (by omega)).trans (regs i (by omega)))
    · change y.fieldOps ≤ s.fieldOps+2*cycleFee k f.natDegree h at feeC
      change _ ≤ y.fieldOps+bs.length*(2*cycleFee k f.natDegree h) at feeM
      rw [List.length_cons,Nat.succ_mul];omega
    · change y.fieldSpace ≤ max s.fieldSpace _ at spaceC
      exact spaceM.trans (by change max y.fieldSpace _ ≤ _; omega)

end ANTLocal.Ch20.FastFactor
end
