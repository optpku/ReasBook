/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFUnaryDecode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFInputRelocation
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFParameterSetup
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge
open SEFUnaryDecode
open AntStatements.Ch9.RN (prefixNat prefixNat_binaryDigits)

def setup:List ControlWrite:=[
  ⟨223,.add,reg 258,imm 260⟩,⟨224,.add,.indirect 223,imm 0⟩,
  ⟨223,.add,reg 223,reg 224⟩,⟨223,.add,reg 223,imm 1⟩,
  .literal 220 0,.literal 225 0]
def tape (pc:ℕ):Program:=(ANTLocal.RandomIntRAM.deterministicCode ((controlTape setup).emit pc))++decodeCode (pc+6)


open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

theorem setup_run (P:Program) (pc v y B:ℕ) (m:Memory)
    (loc:Placed P pc (tape pc)) (bound:261+v+(binaryDigits y).length ≤ B) (yb:y ≤ B)
    (nw:m 258=(v:ℤ)) (yw:m (260+v)=((binaryDigits y).length:ℤ))
    (yd:∀i<(binaryDigits y).length,m (261+v+i)=((binaryDigits y).getD i 0:ℤ))
    (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+18,z⟩ (4*y+9*(binaryDigits y).length+7) B ∧
      z 220=(y:ℤ) ∧ (∀ i, 226  ≤  i → z i=m i):=by
  let u:=(binaryDigits y).length
  let a:=Function.update m 223 ((260+v:ℕ):ℤ)
  let b:=Function.update a 224 (u:ℤ)
  let c:=Function.update b 223 ((260+v+u:ℕ):ℤ)
  let d:=Function.update c 223 ((261+v+u:ℕ):ℤ)
  let e:=Function.update d 220 0
  let f:=Function.update e 225 0
  have trace:ControlTrace B setup m f:=by
    apply ControlTrace.next (x:=(v:ℤ)) (y:=260) (z:=((260+v:ℕ):ℤ))
    · exact congrArg some nw
    · rfl
    · simp [arithmetic];ring
    · change 260+v ≤ B;omega
    change ControlTrace B (setup.drop 1) a f
    apply ControlTrace.next (x:=(u:ℤ)) (y:=0) (z:=(u:ℤ))
    · have index:a 223=((260+v:ℕ):ℤ):=Function.update_self ..
      have data:a (260+v)=(u:ℤ):=(Function.update_of_ne (by omega) _ _).trans yw
      simp only [ANTLocal.IntRAM.read,index,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast,data]
    · rfl
    · simp [arithmetic]
    · change u ≤ B;omega
    change ControlTrace B (setup.drop 2) b f
    apply ControlTrace.next (x:=((260+v:ℕ):ℤ)) (y:=(u:ℤ)) (z:=((260+v+u:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,b,a]
    · exact congrArg some (Function.update_self ..)
    · simp [arithmetic]
    · change 260+v+u ≤ B;omega
    change ControlTrace B (setup.drop 3) c f
    apply ControlTrace.next (x:=((260+v+u:ℕ):ℤ)) (y:=1) (z:=((261+v+u:ℕ):ℤ))
    · exact congrArg some (Function.update_self ..)
    · rfl
    · simp [arithmetic];ring
    · change 261+v+u ≤ B;exact bound
    change ControlTrace B (setup.drop 4) d f
    exact ControlTrace.literal (by simp) (ControlTrace.literal (by simp) (.empty _))
  have framing (i:ℕ) (hi:226 ≤ i):f i=m i:=by
    apply trace.frame
    simp [setup,ControlWrite.literal];omega
  obtain ⟨init,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape setup).emit pc)) loc
  have located:Occurs P pc (controlTape setup):=by
    intro i
    exact init i.val (by change i.val<6;exact i.isLt)
  have head:=controlTape_run P pc B setup m f located trace safe
  have tail:Placed P (pc+6) (decodeCode (pc+6)):=rest
  have fit:result (fun i=>(binaryDigits y).getD i 0) u 0=y:=by
    simp only [result,zero_mul,zero_add]
    exact prefixNat_binaryDigits y
  have digits (i:ℕ) (hi:i<u):(binaryDigits y).getD i 0<2:=by
    rw [←List.getElem_eq_getD (h:=hi)]
    by_cases yz:y=0
    · subst y
      have eq:i=0:=by
        have hi':i<1:=by simpa only [u,binaryDigits,↓reduceIte,List.length_cons,List.length_nil]using hi
        omega
      subst i;norm_num [binaryDigits]
    · apply Nat.digits_lt_base (by decide : 1<2)
      have eq:binaryDigits y=Nat.digits 2 y:=by simp only [binaryDigits,if_neg yz]
      rw [←eq]
      exact List.getElem_mem hi
  obtain ⟨z,run,zv,zp,zr,zf⟩:=decode_loop P (pc+6) (261+v) u 0 B (fun i=>(binaryDigits y).getD i 0) f tail
    (by omega) (by rwa [fit]) bound digits (fun i hi=>(framing _ (by omega)).trans (yd i hi))
    (by simp [f,e]) (by simp [f,e,d]) (by simp [f,e,d,c,b]) (boundedPath_final head)
  refine ⟨z,?_,by simpa only [fit]using zv,fun i hi=>(zf i hi).trans (framing i hi)⟩
  have path:=boundedPath_trans head run
  convert path using 1 <;> simp only [setup,List.length_cons,List.length_nil,Nat.reduceAdd,fit,Nat.sub_zero,u] <;> omega

end ANTLocal.Ch15.SEFParameterSetup
end
