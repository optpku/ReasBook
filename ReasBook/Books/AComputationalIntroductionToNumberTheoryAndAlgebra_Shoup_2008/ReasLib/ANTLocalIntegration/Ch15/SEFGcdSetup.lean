/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFGcdBanks
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision (scanRemainder scanDivisor scanNumerator scanWidth trimmedWidth numeratorWidth divisorWidth RoundReady PaddedBits)
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BinaryMerge
open CRT.BitRAM (NaturalWord)

def gcdPointers:List ControlWrite:=[⟨32,.add,reg 190,imm 0⟩,⟨33,.add,reg 191,imm 0⟩,⟨34,.add,reg 192,imm 0⟩]
def gcdSetupCode (pc:ℕ):Program:=widthCode pc 192 40++(widthCode (pc+10) 191 41++
  RandomIntRAM.deterministicCode ((controlTape gcdPointers).emit (pc+20)))

theorem gcd_setup_run (P:Program) (pc n w B d:ℕ) (m:Memory)
    (loc:Placed P pc (gcdSetupCode pc)) (env:ArithmeticReady n w B m)
    (nd:NaturalWord m (bank w 2) (2*w) n) (dd:NaturalWord m (bank w 1) (2*w) d)
    (ncap:n.size+2 ≤ 2*w) (dcap:d.size+2 ≤ 2*w):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+23,z⟩ (13+24*w) B ∧ ArithmeticReady n w B z ∧
      RoundReady z (bank w 0) (bank w 1) (bank w 2) n d:=by
  have room:=env.cap
  obtain ⟨first,rest⟩:=placed_append (xs:=widthCode pc 192 40) loc
  obtain ⟨second,last⟩:=placed_append (xs:=widthCode (pc+10) 191 41) rest
  obtain ⟨u,p,ur,un,uf⟩:=width_run P pc 192 40 (bank w 2) n w B n m first (by decide) (by decide) env
    (env.ctrl.bankPtr 2 (by decide)) (by dsimp [bank];omega) (by dsimp [bank,binaryStop]at room ⊢;omega) nd
  have du:NaturalWord u (bank w 1) (2*w) d:=dd.transport (fun i hi=>uf _
    (by dsimp [bank,scanRemainder];omega) (by dsimp [bank,scanWidth];omega) (by dsimp [bank,trimmedWidth];omega)
    (by dsimp [bank];omega) (by dsimp [bank];omega))
  obtain ⟨v,q,vr,vd,vf⟩:=width_run P (pc+10) 191 41 (bank w 1) n w B d u second (by decide) (by decide) ur
    (ur.ctrl.bankPtr 1 (by decide)) (by dsimp [bank];omega) (by dsimp [bank,binaryStop]at room ⊢;omega) du
  have vn:v 40=(n.size:ℤ):=(vf 40 (by decide) (by decide) (by decide) (by decide) (by decide)).trans un
  have high (i:ℕ) (lo:259 ≤ i):v i=m i:=(vf i (by dsimp [scanRemainder];omega) (by dsimp [scanWidth];omega)
    (by dsimp [trimmedWidth];omega) (by omega) (by omega)).trans
      (uf i (by dsimp [scanRemainder];omega) (by dsimp [scanWidth];omega) (by dsimp [trimmedWidth];omega) (by omega) (by omega))
  let a:=Function.update v 32 (bank w 0:ℤ)
  let b:=Function.update a 33 (bank w 1:ℤ)
  let z:=Function.update b 34 (bank w 2:ℤ)
  have trace:ControlTrace B gcdPointers v z:=by
    apply ControlTrace.next (x:=(bank w 0:ℤ)) (y:=0) (z:=(bank w 0:ℤ))
    · exact congrArg some (vr.ctrl.bankPtr 0 (by decide))
    · rfl
    · simp [arithmetic]
    · change bank w 0 ≤ B;dsimp [bank,binaryStop]at room ⊢;omega
    change ControlTrace B (gcdPointers.drop 1) a z
    apply ControlTrace.next (x:=(bank w 1:ℤ)) (y:=0) (z:=(bank w 1:ℤ))
    · have h:a 191=v 191:=Function.update_of_ne (by decide) _ _;exact congrArg some (h.trans (vr.ctrl.bankPtr 1 (by decide)))
    · rfl
    · simp [arithmetic]
    · change bank w 1 ≤ B;dsimp [bank,binaryStop]at room ⊢;omega
    change ControlTrace B (gcdPointers.drop 2) b z
    apply ControlTrace.next (x:=(bank w 2:ℤ)) (y:=0) (z:=(bank w 2:ℤ))
    · have h:b 192=v 192:=by simp [b,a]
      exact congrArg some (h.trans (vr.ctrl.bankPtr 2 (by decide)))
    · rfl
    · simp [arithmetic]
    · change bank w 2 ≤ B;dsimp [bank,binaryStop]at room ⊢;omega
    exact .empty _
  have placed:Occurs P (pc+20) (controlTape gcdPointers):=by
    intro i;convert last i.val i.isLt using 1 <;>congr 2 <;>omega
  have r:=controlTape_run P (pc+20) B gcdPointers v z placed trace vr.safe
  change BoundedPath P ⟨pc+20,v⟩ ⟨pc+23,z⟩ 3 B at r
  have frame (i:ℕ) (lo:64 ≤ i):z i=v i:=by apply trace.frame;simp [gcdPointers];omega
  have zh (i:ℕ) (lo:259 ≤ i):z i=m i:=(frame i (by omega)).trans (high i lo)
  have nr:NaturalWord z (bank w 2) (2*w) n:=nd.transport (fun i hi=>zh _ (by dsimp [bank];omega))
  have dr:NaturalWord z (bank w 1) (2*w) d:=dd.transport (fun i hi=>zh _ (by dsimp [bank];omega))
  refine ⟨z,?_,vr.controls_frame (boundedPath_final r) (fun i lo hi=>frame i (by omega)) (fun i hi=>frame i (by omega)),?_,?_,?_,?_,?_,?_,?_⟩
  · apply boundedPath_mono (boundedPath_trans p (boundedPath_trans q r));omega
  · simp [z,b,a,scanRemainder]
  · simp [z,b,a,scanDivisor]
  · simp [z,scanNumerator]
  · simpa [z,b,a,numeratorWidth]using vn
  · simpa [z,b,a,divisorWidth]using vd
  · intro i hi;simpa only [CRT.BitRAM.bit]using nr.digits i (by omega)
  · intro i hi;simpa only [CRT.BitRAM.bit]using dr.digits i (by omega)
end ANTLocal.Ch15.SEFProduct
end
