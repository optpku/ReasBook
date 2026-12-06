/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFGcdTail
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BitRAM (NaturalWord)

def finalCode (pc:ℕ):Program:=differenceCode pc++
  (RandomIntRAM.deterministicCode (gcdBanks.emit (pc+51))++
  (gcdSetupCode (pc+78)++gcdTailCode (pc+101)))

theorem final_run_sites (P:Program) (pc n w B x y:ℕ) (m:Memory)
    (loc:Placed P pc (finalCode pc)) (env:ArithmeticReady n w B m)
    (nx:x<n) (ny:y<n) (hw:0<w) (capacity:n.size+2 ≤ 2*w)
    (xw:NaturalWord m (bank w 0) (2*w) x) (yw:NaturalWord m (bank w 2) (2*w) y):
    ∃z,BoundedPath P ⟨pc,m⟩ z (10000*(w+1)^2) B ∧
      P.getD z.pc .halt=.halt ∧ outputMatches z.memory [gcdTailValue n (x-y+(y-x))] ∧ pc ≤ z.pc:=by
  let d:=x-y+(y-x)
  have hn:0<n:=by omega
  have dn:d ≤ n:=by dsimp [d];omega
  have dsize:d.size ≤ n.size:=Nat.size_le_size dn
  obtain ⟨first,rest⟩:=placed_append (xs:=differenceCode pc) loc
  obtain ⟨banks,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (gcdBanks.emit (pc+51))) rest
  obtain ⟨setup,tail⟩:=placed_append (xs:=gcdSetupCode (pc+78)) rest
  obtain ⟨a,p,ar,aw⟩:=difference_run P pc n w B x y m first env xw yw
  have bankCode:Occurs P (pc+51) gcdBanks:=by intro i;exact banks i.val i.isLt
  obtain ⟨b,q,br,bd,bn⟩:=gcd_banks_run P (pc+51) n w B d a bankCode ar aw
  obtain ⟨c,r,cr,ready⟩:=gcd_setup_run P (pc+78) n w B d b setup br bn bd capacity (by omega)
  obtain ⟨z,last,halt,out,site⟩:=gcd_tail_run_sites P (pc+101) n d w B c tail hn hw dn capacity ready cr.heap cr.safe cr.cap
  refine ⟨z,?_,halt,out,by omega⟩
  apply boundedPath_mono (boundedPath_trans p (boundedPath_trans q (boundedPath_trans r last)))
  have nc:bitLength (n:ℤ) ≤ 2*w:=by unfold bitLength;simp only [Int.natAbs_natCast];omega
  have dc:bitLength (d:ℤ) ≤ 2*w:=by unfold bitLength;simp only [Int.natAbs_natCast];omega
  have loop:=ANT.Ch4.AdaptiveDivision.euclidMachineClock_le n d dn
  have product:bitLength (n:ℤ)*bitLength (d:ℤ) ≤ (2*w)*(2*w):=Nat.mul_le_mul nc dc
  dsimp [gcdTailCost]
  nlinarith
theorem final_run (P:Program) (pc n w B x y:ℕ) (m:Memory)
    (loc:Placed P pc (finalCode pc)) (env:ArithmeticReady n w B m)
    (nx:x<n) (ny:y<n) (hw:0<w) (capacity:n.size+2 ≤ 2*w)
    (xw:NaturalWord m (bank w 0) (2*w) x) (yw:NaturalWord m (bank w 2) (2*w) y):
    ∃z,BoundedPath P ⟨pc,m⟩ z (10000*(w+1)^2) B ∧
      P.getD z.pc .halt=.halt ∧ outputMatches z.memory [gcdTailValue n (x-y+(y-x))]:=by
  obtain ⟨z,path,halt,out,site⟩:=final_run_sites P pc n w B x y m loc env nx ny hw capacity xw yw
  exact ⟨z,path,halt,out⟩
end ANTLocal.Ch15.SEFProduct
end
