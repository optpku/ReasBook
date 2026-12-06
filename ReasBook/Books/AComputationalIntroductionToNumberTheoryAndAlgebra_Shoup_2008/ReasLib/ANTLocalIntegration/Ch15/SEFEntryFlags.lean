/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryProgram
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryFlags
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open SEFProduct SEFCollection
open CRT.BitRAM (stagedTransfer stagedTransfer_run)

def clear:=stagedTransfer ⟨213,213,207⟩ true

theorem clear_run (P:Program) (pc n t y w B:ℕ) (m:Memory) (loc:Occurs P pc clear)
    (s:Ready n y w t (exponents t y) B m) (cnt:Counters t y w 0 m)
    (fp:m 213=(flags t y w:ℤ)) (room:flags t y w+rowCount y ≤ B):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+9,z⟩ (4+6*rowCount y) B ∧
      Ready n y w t (exponents t y) B z ∧ Counters t y w 0 z ∧
      (∀i<rowCount y,z (flags t y w+i)=0) ∧ (∀i,128 ≤ i→i<259→z i=m i):=by
  have top:=s.tab.aboveT
  have chain: t ≤ exponents t y ∧ exponents t y ≤ roots t y ∧ roots t y ≤ matrix t y w ∧ matrix t y w ≤ flags t y w:=by
    simp only [exponents,roots,matrix,flags];omega
  have high:binaryStop w ≤ flags t y w:=by omega
  obtain ⟨z,path,zeros,frame⟩:=stagedTransfer_run P pc (flags t y w) (flags t y w) (rowCount y) B ⟨213,213,207⟩ m true loc
    (by decide) (by decide) (by decide) fp fp cnt.count (by dsimp [binaryStop]at high;omega)
    (by dsimp [binaryStop]at high;omega) room room (.inl le_rfl) s.safe
  have below (i:ℕ) (lo:128 ≤ i) (hi:i<flags t y w):z i=m i:=frame i lo (.inl hi)
  have regs (i:ℕ) (lo:128 ≤ i) (hi:i<259):z i=m i:=below i lo (by dsimp [binaryStop]at high;omega)
  have ready:Ready n y w t (exponents t y) B z:=by
    refine ⟨?_,?_,?_,?_,?_,boundedPath_final path,s.room⟩
    · exact ⟨fun i hi=>(regs _ (by omega) (by omega)).trans (s.ctrl.bankPtr i hi),
        (regs _ (by decide) (by decide)).trans s.ctrl.width,(regs _ (by decide) (by decide)).trans s.ctrl.wide,
        (regs _ (by decide) (by decide)).trans s.ctrl.zero,(regs _ (by decide) (by decide)).trans s.ctrl.one,
        (regs _ (by decide) (by decide)).trans s.ctrl.seed⟩
    · refine ⟨(regs _ (by decide) (by decide)).trans s.tab.tablePtr,(regs _ (by decide) (by decide)).trans s.tab.tableEnd,
        (regs _ (by decide) (by decide)).trans s.tab.destPtr,s.tab.aboveT,s.tab.aboveF,s.tab.tableBound,s.tab.destBound,s.tab.apart,s.tab.primes,?_⟩
      intro i hi
      apply Eq.trans (below _ (by dsimp [binaryStop]at top;omega) ?_) (s.tab.contents i hi)
      dsimp [exponents,primeCount]at chain;omega
    · exact s.nw.transport (fun i hi=>below _ (by dsimp [bank];omega) (by dsimp [bank,binaryStop]at high ⊢;omega))
    · intro j hj i wi hi
      apply Eq.trans (below _ (by dsimp [bank];omega) ?_) (s.pad j hj i wi hi)
      interval_cases j <;>dsimp [bank,binaryStop]at high ⊢ <;>omega
    · intro i lo hi;rw [below i (by omega) (by omega)];exact s.heap i lo hi
  have counters:Counters t y w 0 z:=⟨(regs _ (by decide) (by decide)).trans cnt.root,
    (regs _ (by decide) (by decide)).trans cnt.index,(regs _ (by decide) (by decide)).trans cnt.d,
    (regs _ (by decide) (by decide)).trans cnt.row,(regs _ (by decide) (by decide)).trans cnt.count⟩
  exact ⟨z,path,ready,counters,by simpa using zeros,regs⟩

def entryCode:Program:=SEFEntryProgram.entryCode++RandomIntRAM.deterministicCode (clear.emit 104)
def cost (n y:ℕ):ℕ:=SEFEntryProgram.cost n y+4+6*rowCount y

theorem ready (P:Program) (n y B:ℕ) (loc:Placed P 0 entryCode) (pos:2 ≤ y)
    (initial:512*((serialize [(n:ℤ),(y:ℤ)]).length+SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]+1) ≤ B)
    (decode:261+(binaryDigits n).length+(binaryDigits y).length ≤ B)
    (tableRoom:binaryStop ((binaryDigits n).length+1)+y ≤ B) (primes:2*y ≤ B)
    (room:flags (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1)+rowCount y ≤ B):
    ∃z,BoundedPath P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ ⟨113,z⟩ (cost n y) B ∧
      Ready n y ((binaryDigits n).length+1) (binaryStop ((binaryDigits n).length+1))
        (exponents (binaryStop ((binaryDigits n).length+1)) y) B z ∧
      Counters (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1) 0 z ∧
      z 212=(matrix (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1):ℤ) ∧
      z 213=(flags (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1):ℤ) ∧
      z 214=(exponents (binaryStop ((binaryDigits n).length+1)) y:ℤ) ∧
      z 215=(roots (binaryStop ((binaryDigits n).length+1)) y:ℤ) ∧
      ∀i<rowCount y,z (flags (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1)+i)=0:=by
  obtain ⟨start,last⟩:=placed_append (xs:=SEFEntryProgram.entryCode) loc
  have endCode:Occurs P 104 clear:=fun i=>last i.val i.isLt
  obtain ⟨m,path,s,c,mM,mF,mE,mR⟩:=SEFEntryProgram.ready P n y B start pos initial decode tableRoom primes room
  obtain ⟨z,finish,zr,zc,zf,fr⟩:=clear_run P 104 n (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1) B m endCode s c mF room
  refine ⟨z,?_,zr,zc,(fr _ (by decide) (by decide)).trans mM,(fr _ (by decide) (by decide)).trans mF,
    (fr _ (by decide) (by decide)).trans mE,(fr _ (by decide) (by decide)).trans mR,zf⟩
  apply boundedPath_mono (boundedPath_trans path finish);dsimp [cost];omega
end ANTLocal.Ch15.SEFEntryFlags
end
