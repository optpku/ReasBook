/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFGcdOutput
import Mathlib.Tactic
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision (divisorWidth numeratorWidth RoundReady adaptiveLoopBlock euclidMachineClock)
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

def gcdTailCode (pc:ℕ):Program:=
  [.branch .eq (reg divisorWidth) (imm 0) (pc+99)]++
  (RandomIntRAM.deterministicCode (adaptiveLoopBlock.emit (pc+1))++
  ([.branch .eq (reg numeratorWidth) (imm 1) (pc+99)]++
  (RandomIntRAM.deterministicCode (ANT.Ch4.AdaptiveDivision.canonicalGcdOutput.emit (pc+84))++
  ([.halt]++(RandomIntRAM.deterministicCode (rejectBlock.emit (pc+99))++[.halt])))))

def gcdTailValue (n d:ℕ):ℤ:=if d=0 ∨ Nat.gcd n d=1 then -1 else (Nat.gcd n d:ℤ)
def gcdTailCost (n d w:ℕ):ℕ:=16+10*w+euclidMachineClock n d

set_option maxHeartbeats 1200000 in
private theorem loop_length (pc:ℕ):
    (RandomIntRAM.deterministicCode (adaptiveLoopBlock.emit pc)).length=82:=by
  simp only [RandomIntRAM.deterministicCode,List.length_map]
  rfl
private theorem output_length (pc:ℕ):
    (RandomIntRAM.deterministicCode (ANT.Ch4.AdaptiveDivision.canonicalGcdOutput.emit pc)).length=14:=rfl
private theorem reject_length (pc:ℕ):
    (RandomIntRAM.deterministicCode (rejectBlock.emit pc)).length=4:=rfl

set_option maxHeartbeats 2500000 in
theorem gcd_tail_run_sites (P:Program) (pc n d w B:ℕ) (m:Memory)
    (loc:Placed P pc (gcdTailCode pc)) (hn:0<n) (hw:0<w) (order:d ≤ n) (capacity:n.size+2 ≤ 2*w)
    (ready:RoundReady m (bank w 0) (bank w 1) (bank w 2) n d)
    (heap:BinaryHeap (binaryStop w) m) (safe:StoreBound B m) (room:binaryStop w ≤ B):
    ∃z,BoundedPath P ⟨pc,m⟩ z (gcdTailCost n d w) B ∧
      P.getD z.pc .halt=.halt ∧ outputMatches z.memory [gcdTailValue n d] ∧ pc ≤ z.pc:=by
  obtain ⟨gate,rest⟩:=placed_append (xs:=[.branch .eq (reg divisorWidth) (imm 0) (pc+99)]) loc
  obtain ⟨loop,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (adaptiveLoopBlock.emit (pc+1))) rest
  simp only [loop_length,output_length,reject_length,List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd,Nat.add_assoc]at rest
  obtain ⟨one,rest⟩:=placed_append (xs:=[.branch .eq (reg numeratorWidth) (imm 1) (pc+99)]) rest
  simp only [loop_length,output_length,reject_length,List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd,Nat.add_assoc]at rest
  obtain ⟨output,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (ANT.Ch4.AdaptiveDivision.canonicalGcdOutput.emit (pc+84))) rest
  simp only [loop_length,output_length,reject_length,List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd,Nat.add_assoc]at rest
  obtain ⟨haltOut,rest⟩:=placed_append (xs:=[Instruction.halt]) rest
  simp only [loop_length,output_length,reject_length,List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd,Nat.add_assoc]at rest
  obtain ⟨reject,haltReject⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (rejectBlock.emit (pc+99))) rest
  simp only [reject_length,Nat.add_assoc]at haltReject
  have start:P.getD pc .halt=.branch .eq (reg divisorWidth) (imm 0) (pc+99):=by simpa using gate 0 (by change 0<1;decide)
  have zeroOut:Occurs P (pc+99) rejectBlock:=by
    intro i;exact reject i.val i.isLt
  have haltr:P.getD (pc+103) .halt=.halt:=by
    change Placed P (pc+1+82+1+14+1+4) [.halt]at haltReject
    simpa only [Nat.add_assoc,Nat.add_zero,List.getD_cons_zero]using haltReject 0 (by change 0<1;decide)
  have hB:0<B:=by dsimp [binaryStop]at room;omega
  by_cases dz:d=0
  · have branch:BoundedPath P ⟨pc,m⟩ ⟨pc+99,m⟩ 1 B:=by
      simpa [comparison,dz]using branch_path start (congrArg some ready.divWidth) (y:=0) rfl safe
    obtain ⟨z,path,out⟩:=reject_run P (pc+99) B m zeroOut hB safe
    refine ⟨⟨pc+103,z⟩,?_,haltr,?_,by dsimp;omega⟩
    · apply boundedPath_mono (boundedPath_trans branch path);dsimp [gcdTailCost];omega
    · simpa [gcdTailValue,dz]using out
  · have positive:0<d.size:=Nat.size_pos.mpr (Nat.pos_of_ne_zero dz)
    have branch:BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B:=by
      have nz:(d.size:ℤ)≠0:=by omega
      simpa [comparison,show d.size≠0 by omega]using branch_path start (congrArg some ready.divWidth) (y:=0) rfl safe
    have placed:Occurs P (pc+1) adaptiveLoopBlock:=fun i=>loop i.val i.isLt
    have banks:ANT.Ch4.AdaptiveDivision.TripleBanks (bank w 0) (bank w 1) (bank w 2) (2*w):=by
      constructor <;>dsimp [bank] <;>omega
    obtain ⟨u,a,b,c,run,ur,ub,uh,window⟩:=adaptiveLoop_store P (pc+1) (bank w 0) (bank w 1) (bank w 2)
      (2*w) n d (binaryStop w) B m placed banks ready order capacity
      (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega)
      (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega)
      (by dsimp [binaryStop];omega) (by dsimp [binaryStop]at room;omega) heap safe
    have oneAt:P.getD (pc+83) .halt=.branch .eq (reg numeratorWidth) (imm 1) (pc+99):=by
      change Placed P (pc+1+82) [_]at one
      simpa only [Nat.add_assoc,Nat.add_zero,List.getD_cons_zero]using one 0 (by change 0<1;decide)
    by_cases isone:Nat.gcd n d=1
    · have choose:BoundedPath P ⟨pc+83,u⟩ ⟨pc+99,u⟩ 1 B:=by
        simpa [comparison,isone]using branch_path oneAt (congrArg some ur.numWidth) (y:=1) rfl (boundedPath_final run)
      obtain ⟨z,path,out⟩:=reject_run P (pc+99) B u zeroOut hB (boundedPath_final run)
      refine ⟨⟨pc+103,z⟩,?_,haltr,?_,by dsimp;omega⟩
      · apply boundedPath_mono (boundedPath_trans branch (boundedPath_trans run (boundedPath_trans choose path)));dsimp [gcdTailCost];omega
      · simpa [gcdTailValue,isone]using out
    · have gpos:0<Nat.gcd n d:=Nat.gcd_pos_of_pos_left _ hn
      have szne:(Nat.gcd n d).size≠1:=by
        intro h
        have small:=Nat.size_le.mp (show (Nat.gcd n d).size ≤ 1 by omega)
        norm_num at small;omega
      have choose:BoundedPath P ⟨pc+83,u⟩ ⟨pc+84,u⟩ 1 B:=by
        have nz:((Nat.gcd n d).size:ℤ)≠1:=by exact_mod_cast szne
        simpa [comparison,szne]using branch_path oneAt (congrArg some ur.numWidth) (y:=1) rfl (boundedPath_final run)
      have placedOut:Occurs P (pc+84) ANT.Ch4.AdaptiveDivision.canonicalGcdOutput:=by
        intro i;exact output i.val i.isLt
      have size:(Nat.gcd n d).size ≤ 2*w:=(Nat.size_le_size (Nat.gcd_le_left d hn)).trans (by omega)
      obtain ⟨z,path,out⟩:=gcd_encode_run P (pc+84) c (Nat.gcd n d) w B u placedOut window.uLo
        (by simpa only [←Nat.mul_assoc,Nat.reduceMul]using window.uHi) ur.numPtr ur.numWidth ur.numerator size hw room (boundedPath_final run)
      have halt:P.getD (pc+98) .halt=.halt:=by
        change Placed P (pc+1+82+1+14) [.halt]at haltOut
        simpa only [Nat.add_assoc,Nat.add_zero,List.getD_cons_zero]using haltOut 0 (by change 0<1;decide)
      refine ⟨⟨pc+98,z⟩,?_,halt,?_,by dsimp;omega⟩
      · apply boundedPath_mono (boundedPath_trans branch (boundedPath_trans run (boundedPath_trans choose path)));dsimp [gcdTailCost];omega
      · simpa [gcdTailValue,dz,isone]using out
theorem gcd_tail_run (P:Program) (pc n d w B:ℕ) (m:Memory)
    (loc:Placed P pc (gcdTailCode pc)) (hn:0<n) (hw:0<w) (order:d ≤ n) (capacity:n.size+2 ≤ 2*w)
    (ready:RoundReady m (bank w 0) (bank w 1) (bank w 2) n d)
    (heap:BinaryHeap (binaryStop w) m) (safe:StoreBound B m) (room:binaryStop w ≤ B):
    ∃z,BoundedPath P ⟨pc,m⟩ z (gcdTailCost n d w) B ∧
      P.getD z.pc .halt=.halt ∧ outputMatches z.memory [gcdTailValue n d]:=by
  obtain ⟨z,path,halt,out,site⟩:=gcd_tail_run_sites P pc n d w B m loc hn hw order capacity ready heap safe room
  exact ⟨z,path,halt,out⟩
end ANTLocal.Ch15.SEFProduct
end
