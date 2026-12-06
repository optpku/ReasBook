/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryCounters
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothPrimeTable
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryTable
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge
open CRT.BitRAM (NaturalWord)
open SEFProduct SEFCollection

def tape (pc:ℕ):Program:=SmoothPrimeTest.tableCode pc++
  RandomIntRAM.deterministicCode ((controlTape SEFEntryCounters.writes).emit (pc+14))

theorem table_ready (P:Program) (pc n t y w B:ℕ) (m:Memory)
    (loc:Placed P pc (tape pc)) (pos:2 ≤ y) (width:0<w) (base:binaryStop w ≤ t)
    (room:flags t y w+rowCount y ≤ B) (tableRoom:t+y ≤ B) (primes:2*y ≤ B)
    (ports:Ports m w) (tab:m 198=(t:ℤ)) (cut:m 27=(y:ℤ)) (tab0:m 28=(t:ℤ))
    (word:NaturalWord m (bank w 5) w n) (heap:BinaryHeap (binaryStop w) m)
    (pad:∀j,j<2→∀i,w ≤ i→i<2*w→m (bank w j+i)=0) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+31,z⟩ (20+(y-1)*(10+6*y)) B ∧
      Ready n y w t (exponents t y) B z ∧ Counters t y w 0 z ∧
      z 212=(matrix t y w:ℤ) ∧ z 213=(flags t y w:ℤ) ∧
      z 214=(exponents t y:ℤ) ∧ z 215=(roots t y:ℤ):=by
  obtain ⟨first,last⟩:=placed_append (xs:=SmoothPrimeTest.tableCode pc) loc
  obtain ⟨u,run,endpoint,contents,uf⟩:=SmoothPrimeTest.tableCode_run P pc y t B m first pos
    (by dsimp [binaryStop]at base;omega) tableRoom cut tab0 safe
  have old (i:ℕ) (lo:27 ≤ i) (hi:i<t):u i=m i:=uf i lo (.inl hi)
  have reg (i:ℕ) (lo:190 ≤ i) (hi:i<259):u i=m i:=old i (by omega) (by dsimp [binaryStop]at base;omega)
  have up:Ports u w:=SEFEntryBuffers.ports_frame ports reg
  have uTab:u 198=(t:ℤ):=(reg _ (by decide) (by decide)).trans tab
  have next:ANT.Ch4.TwoSquaresMachine.Timing.Occurs P (pc+14) (controlTape SEFEntryCounters.writes):=by
    intro i;exact last i.val (by change i.val<17;exact i.isLt)
  obtain ⟨z,finish,zPorts,controls,zTable,zEnd,zDest,zM,zF,zE,zR,zf⟩:=
    SEFEntryCounters.counters_run P (pc+14) t y w B u next width base endpoint uTab up room (boundedPath_final run)
  have below (i:ℕ) (lo:259 ≤ i) (hi:i<t):z i=m i:=(zf i lo).trans (old i (by omega) hi)
  have ELe:exponents t y ≤ roots t y:=Nat.le_add_right ..
  have RLe:roots t y ≤ matrix t y w:=Nat.le_add_right ..
  have MLe:matrix t y w ≤ flags t y w:=Nat.le_add_right ..
  have dest:exponents t y+columns y ≤ B:=by
    have h:=e_before_root (i:=0) (y:=y) (by dsimp [rowCount];omega) t
    simp only [eAddr,zero_mul,Nat.add_zero]at h
    omega
  have tE:t ≤ exponents t y:=Nat.le_add_right ..
  have ready:Ready n y w t (exponents t y) B z:=by
    refine ⟨zPorts,⟨zTable,zEnd,zDest,base,base.trans tE,?_,?_,.inl le_rfl,primes,?_⟩,?_,?_,?_,boundedPath_final finish,?_⟩
    · dsimp [exponents,primeCount]at ELe;omega
    · exact dest
    · intro i hi
      exact (zf _ (by dsimp [binaryStop]at base;omega)).trans (contents i hi)
    · exact word.transport (fun i hi=>below _ (by dsimp [bank];omega) (by dsimp [bank,binaryStop]at base ⊢;omega))
    · intro j hj i wi hi
      rw [below _ (by dsimp [bank];omega) (by interval_cases j <;>dsimp [bank,binaryStop]at base ⊢ <;>omega)]
      exact pad j hj i wi hi
    · intro i lo hi;rw [below i lo (by omega)];exact heap i lo hi
    · omega
  refine ⟨z,?_,ready,controls,zM,zF,zE,zR⟩
  have both:=boundedPath_trans run finish
  convert both using 1 <;>omega
end ANTLocal.Ch15.SEFEntryTable
end
