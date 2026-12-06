/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivCorrectCore

@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4 ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open ANT.Ch4.AdaptiveDivision (scanRemainder scanWidth trimmedWidth trimBlock)
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM

def measureRem := seq (controlTape (copyWrites [(scanRemainder,221),(scanWidth,workWidth)])) trimBlock
def passFloor := controlTape []
def correctIfRemainder := twoWay .eq (reg trimmedWidth) (imm 0) correctMagnitudes passFloor
def chooseFloor := twoWay .eq (reg signA) (reg signB) correctIfRemainder passFloor
def floorCorrection := seq measureRem chooseFloor

theorem floorCorrection_accurate : accurate floorCorrection := accurate_seq (fun _ => rfl)
  (accurate_twoWay (accurate_twoWay (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl))

private theorem measureRem_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc measureRem) (ready : DivisionWords a b m)
    (safe : StoreBound B m) (room : 259+16*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+9,z⟩ (4+6*pairLength a b) B ∧ DivisionWords a b z ∧
      z trimmedWidth=(((a.natAbs%b.natAbs).size):ℤ) := by
  let n:=pairLength a b
  let r:=divBank n 4
  let moves : List (ℕ×ℕ) := [(scanRemainder,221),(scanWidth,workWidth)]
  let mid:=snapshotMemory m moves m
  obtain ⟨cfg,trim⟩:=occurs_seq (a:=controlTape (copyWrites moves)) loc rfl
  obtain ⟨setPath,frame⟩:=snapshotCopies_run P pc 128 B moves m cfg (by
    intro p hp
    simp only [moves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide) safe
  have keep (i : ℕ) (hi : 128 ≤ i) : mid i=m i := frame i (by simp [moves,scanWidth,scanRemainder];omega)
  have word : NaturalWord mid r n (a.natAbs%b.natAbs) := ready.remainder.transport (fun i hi => keep _ (by dsimp [r,divBank];omega))
  have base : mid scanRemainder = (r:ℤ) := by simpa [mid,moves,snapshotMemory] using ready.remAddress
  have width : mid scanWidth = (n:ℤ) := by simpa [mid,moves,snapshotMemory] using ready.width
  obtain ⟨z,path,sz,fr⟩:=InverseReadout.trimBlock_bounded P (pc+2) r n (a.natAbs%b.natAbs) B mid
    trim (by dsimp [r,divBank];omega) base width word.value word.binary (boundedPath_final setPath)
    (by dsimp [r,divBank,n];omega)
  refine ⟨z,boundedPath_mono (boundedPath_trans setPath path) (by change 2+(2+6*n) ≤ 4+6*n;omega),
    ready.preserve ?_,sz⟩
  intro i hi _
  exact (fr i (by dsimp [ptr];omega) (by dsimp [trimmedWidth];omega)).trans (keep i hi)

private theorem passFloor_run (P : Program) (e B budget : ℕ) (m : Memory)
    (loc : Occurs P e passFloor) (safe : StoreBound B m) :
    BoundedPath P ⟨e,m⟩ ⟨e+passFloor.length,m⟩ budget B :=
  boundedPath_mono (controlTape_run P e B [] m m loc (.empty _) safe) (Nat.zero_le budget)

private theorem correctIfRemainder_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (bne : b ≠ 0)
    (loc : Occurs P pc correctIfRemainder) (ready : DivisionWords a b m)
    (different : (asBool a != asBool b)=true)
    (sz : m trimmedWidth=(((a.natAbs%b.natAbs).size):ℤ)) (safe : StoreBound B m)
    (room : 259+16*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+correctIfRemainder.length,z⟩ (21+36*pairLength a b) B ∧
      CorrectionWords a b (floorQMag a b) (floorRMag a b) z := by
  let n:=pairLength a b
  let r:=a.natAbs%b.natAbs
  rw [show 21+36*pairLength a b=(19+36*n)+2 by dsimp [n];omega]
  refine twoWay_run P pc B (19+36*n) m .eq (reg trimmedWidth) (imm 0) (r.size:ℤ) 0
    correctMagnitudes passFloor _ loc (fun _ => rfl) (congrArg some sz) rfl safe ?_ ?_
  · intro guard e site
    have nonzero : a.natAbs%b.natAbs ≠ 0 := by
      intro h
      simp [comparison,r,h] at guard
    obtain ⟨out,path,ok⟩:=correctMagnitudes_run P e B a b m bne ready site safe room
    exact ⟨out,path,by simpa [floorQMag,floorRMag,correctFlag,different,nonzero] using ok⟩
  · intro guard e site
    have zero : a.natAbs%b.natAbs=0 := by
      by_contra h
      have positive : 0<r.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
      simp [comparison] at guard
      omega
    exact ⟨m,passFloor_run P e B _ m site safe,by simpa [floorQMag,floorRMag,correctFlag,zero] using ready.pair⟩

/-- The output quotient remains in bank 12 (pointed to by register 222);
the remainder remains in bank 4 (register 221). Signs and width survive. -/
theorem floorCorrection_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (bne : b ≠ 0)
    (loc : Occurs P pc floorCorrection) (ready : DivisionWords a b m)
    (safe : StoreBound B m) (room : 259+16*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+floorCorrection.length,z⟩ (27+42*pairLength a b) B ∧
      CorrectionWords a b (floorQMag a b) (floorRMag a b) z := by
  let n:=pairLength a b
  obtain ⟨measure,branch⟩:=occurs_seq (a:=measureRem) loc rfl
  obtain ⟨s,p,ok,sz⟩:=measureRem_run P pc B a b m measure ready safe room
  have cut:=twoWay_run P (pc+9) B (21+36*n) s .eq (reg signA) (reg signB)
    (signBit (asBool a)) (signBit (asBool b)) correctIfRemainder passFloor
    (CorrectionWords a b (floorQMag a b) (floorRMag a b)) branch (accurate_twoWay (fun _ => rfl) (fun _ => rfl))
    (congrArg some ok.signLeft) (congrArg some ok.signRight) (boundedPath_final p)
  obtain ⟨z,path,h⟩:=cut (by
    intro guard e site
    have neg : (asBool a != asBool b)=true := by
      cases ea : (asBool a) <;> cases eb : (asBool b) <;> simp_all [signBit,comparison]
    exact correctIfRemainder_run P e B a b s bne site ok neg sz (boundedPath_final p) room) (by
    intro guard e site
    have same : (asBool a != asBool b)=false := by
      cases ea : (asBool a) <;> cases eb : (asBool b) <;> simp_all [signBit,comparison]
    exact ⟨s,passFloor_run P e B _ s site (boundedPath_final p),
      by simpa [floorQMag,floorRMag,correctFlag,same] using ok.pair⟩)
  have chain:=boundedPath_trans p path
  exact ⟨z,boundedPath_mono chain (by dsimp [n];omega),h⟩

end Ch3.SignedArithmetic
