/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLInputCopy
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLInput
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge

def span (widths:List ℕ):ℕ:=(widths.map (·+2)).sum

def HeaderChain (m:Memory) (base:ℕ):List ℕ → Prop
  | [] => True
  | k::ks => m base=(k:ℤ) ∧ HeaderChain m (base+k+2) ks

def scanWrites:ℕ → List ControlWrite
  | 0 => []
  | n+1 => ⟨1,.add,reg 1,.indirect 1⟩::⟨1,.add,reg 1,imm 2⟩::scanWrites n

theorem chain_transport {m z:Memory} {base:ℕ} {ks:List ℕ}
    (h:HeaderChain m base ks) (frame:∀j,base ≤ j → z j=m j):HeaderChain z base ks:=by
  induction ks generalizing base with
  | nil=>trivial
  | cons k ks ih=>exact ⟨(frame base le_rfl).trans h.1,ih h.2 (fun j hj=>frame j (by omega))⟩

theorem scan_trace (ks:List ℕ) (base B:ℕ) (m:Memory) (low:2 ≤ base)
    (room:base+span ks ≤ B) (pos:m 1=(base:ℤ)) (heads:HeaderChain m base ks):
    ∃out,ControlTrace B (scanWrites ks.length) m out ∧
      out 1=((base+span ks:ℕ):ℤ) ∧ (∀j,j≠1 → out j=m j):=by
  induction ks generalizing base m with
  | nil=>exact ⟨m,.empty _,by simpa[span]using pos,fun _ _=>rfl⟩
  | cons k ks ih=>
    let a:=Function.update m 1 ((base+k:ℕ):ℤ)
    let b:=Function.update a 1 ((base+k+2:ℕ):ℤ)
    have nxt:HeaderChain b (base+k+2) ks:=chain_transport heads.2 (by
      intro j hj;simp only[b,a,Function.update_of_ne (by omega:j≠1)])
    have fit:base+k+2+span ks ≤ B:=by simpa[span,Nat.add_assoc]using room
    obtain ⟨out,trace,one,frame⟩:=ih (base+k+2) b (by omega) fit (Function.update_self ..) nxt
    refine ⟨out,?_,?_,fun j hj=>(frame j hj).trans ?_⟩
    · change ControlTrace B (_::_::_) m out
      apply ControlTrace.next (x:=(base:ℤ)) (y:=(k:ℤ)) (z:=((base+k:ℕ):ℤ))
      · exact congrArg some pos
      · simp only[ANTLocal.IntRAM.read,pos,Int.natCast_nonneg,if_pos,Int.toNat_natCast,heads.1]
      · simp[arithmetic]
      · simpa only[Int.natAbs_natCast]using(show base+k ≤ B by omega)
      change ControlTrace B (_::_) a out
      apply ControlTrace.next (x:=((base+k:ℕ):ℤ)) (y:=2) (z:=((base+k+2:ℕ):ℤ))
      · exact congrArg some (Function.update_self ..)
      · rfl
      · simp[arithmetic]
      · simpa only[Int.natAbs_natCast]using(show base+k+2 ≤ B by omega)
      exact trace
    · simpa[span,Nat.add_assoc]using one
    · simp only[b,a,Function.update_of_ne hj]

private theorem encoded_header (pre rest:List ℤ) (z:ℤ):
    inputMemory (pre++z::rest) ((pre.flatMap serializeInteger).length+2)=((binaryDigits z.natAbs).length:ℤ):=by
  simp only[inputMemory,serialize,List.flatMap_append,List.flatMap_cons]
  change ((pre.flatMap serializeInteger)++(serializeInteger z++rest.flatMap serializeInteger)).getD
    ((pre.flatMap serializeInteger).length+1) 0=_
  simp only[List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp[serializeInteger]

theorem encoded_chain (pre xs:List ℤ):
    HeaderChain (inputMemory (pre++xs)) ((pre.flatMap serializeInteger).length+2)
      (xs.map (fun z=>(binaryDigits z.natAbs).length)):=by
  induction xs generalizing pre with
  | nil=>trivial
  | cons z xs ih=>
    refine ⟨encoded_header pre xs z,?_⟩
    have h:=ih (pre++[z])
    have index:((pre++[z]).flatMap serializeInteger).length+2=
        (pre.flatMap serializeInteger).length+2+(binaryDigits z.natAbs).length+2:=by
      simp[serializeInteger,List.flatMap_append];omega
    rw[index]at h
    simpa only[List.append_assoc,List.singleton_append]using h
end ANTLocal.Ch15.SEDLInput
end
