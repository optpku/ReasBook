/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore

@[expose] public section

namespace AKS.IntProgram

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BinaryMerge (ControlWrite ControlTrace controlTape controlTape_run)

def trialCoeffWidth (L : ℕ) : ℕ := L+1
def trialSlotWidth (L : ℕ) : ℕ := 2*trialCoeffWidth L
def trialSpan (L r : ℕ) : ℕ := r*trialSlotWidth L
def trialBaseA (L : ℕ) : ℕ := workBase L + trialSlotWidth L
def trialBaseB (L r : ℕ) : ℕ := trialBaseA L + trialSpan L r
def trialScratchBase (L r : ℕ) : ℕ := trialBaseB L r + trialSpan L r
def trialRhsBase (L r : ℕ) : ℕ := trialScratchBase L r + trialSpan L r

def trialSetupWrites : List ControlWrite :=
  [ControlWrite.copy 183 workBaseReg, ControlWrite.copy 184 inputBaseReg,
   ⟨185,.add,reg inputLengthReg,imm 1⟩, ⟨186,.mul,imm 2,reg 185⟩,
   ControlWrite.copy 189 selectedReg, ⟨194,.mul,reg 189,reg 186⟩,
   ControlWrite.copy 195 inputBaseReg, ControlWrite.copy 196 inputLengthReg,
   ⟨200,.add,reg 183,reg 186⟩, ⟨201,.add,reg 200,reg 194⟩,
   ⟨202,.add,reg 201,reg 194⟩, ⟨203,.add,reg 202,reg 194⟩,
   ControlWrite.literal 228 1, ControlWrite.literal 240 0,
   ControlWrite.literal 241 1, ControlWrite.literal 242 260]

def trialSetupBlock := controlTape trialSetupWrites

def trialSetupCode (pc : ℕ) : Program :=
  deterministicCode (trialSetupBlock.emit pc)

theorem trialSetupCode_length (pc : ℕ) : (trialSetupCode pc).length=16 := rfl

structure TrialSetupRegisters (n r : ℕ) (m : Memory) : Prop where
  work : m 183=(workBase n.size:ℤ)
  modulus : m 184=(inputBase n.size:ℤ)
  width : m 185=(trialCoeffWidth n.size:ℤ)
  stride : m 186=(trialSlotWidth n.size:ℤ)
  degree : m 189=(r:ℤ)
  span : m 194=(trialSpan n.size r:ℤ)
  exponentBase : m 195=(inputBase n.size:ℤ)
  exponentLength : m 196=(n.size:ℤ)
  a : m 200=(trialBaseA n.size:ℤ)
  b : m 201=(trialBaseB n.size r:ℤ)
  scratch : m 202=(trialScratchBase n.size r:ℤ)
  rhs : m 203=(trialRhsBase n.size r:ℤ)
  initialBit : m 228=1
  zero : m 240=0
  one : m 241=1
  heapStart : m 242=260

theorem trialSetup_run {P : Program} {pc n r K : ℕ} {m : Memory}
    (placement : Placed P pc (trialSetupCode pc))
    (save : SavedInput n m) (selected : m selectedReg=(r:ℤ))
    (safe : StoreBound K m) (room : trialRhsBase n.size r+trialSpan n.size r ≤ K) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+16,out⟩ 16 K ∧ TrialSetupRegisters n r out ∧
      ∀ i, i ∉ trialSetupWrites.map ControlWrite.dst → out i=m i := by
  let L := n.size
  let N := inputBase L
  let W := workBase L
  let width := trialCoeffWidth L
  let slot := trialSlotWidth L
  let span := trialSpan L r
  let a := trialBaseA L
  let b := trialBaseB L r
  let scratch := trialScratchBase L r
  let rhs := trialRhsBase L r
  have hl : L ≤ K := by have h := safe inputLengthReg; simpa only [save.length,Int.natAbs_natCast] using h
  have hn : N ≤ K := by have h := safe inputBaseReg; simpa only [save.base,Int.natAbs_natCast] using h
  have hw : W ≤ K := by have h := safe workBaseReg; simpa only [save.work,Int.natAbs_natCast] using h
  have hr : r ≤ K := by have h := safe selectedReg; simpa only [selected,Int.natAbs_natCast] using h
  have hwidth : width ≤ slot := by change width ≤ 2*width; omega
  have slotEq : slot=2*width := rfl
  have aEq : a=W+slot := rfl
  have bEq : b=a+span := rfl
  have scratchEq : scratch=b+span := rfl
  have rhsEq : rhs=scratch+span := rfl
  have small : rhs+span ≤ K := room
  have highBase : 260 ≤ W := by dsimp [W, workBase,inputBase]; omega
  let m1 := Function.update m 183 (W:ℤ)
  let m2 := Function.update m1 184 (N:ℤ)
  let m3 := Function.update m2 185 (width:ℤ)
  let m4 := Function.update m3 186 (slot:ℤ)
  let m5 := Function.update m4 189 (r:ℤ)
  let m6 := Function.update m5 194 (span:ℤ)
  let m7 := Function.update m6 195 (N:ℤ)
  let m8 := Function.update m7 196 (L:ℤ)
  let m9 := Function.update m8 200 (a:ℤ)
  let m10 := Function.update m9 201 (b:ℤ)
  let m11 := Function.update m10 202 (scratch:ℤ)
  let m12 := Function.update m11 203 (rhs:ℤ)
  let m13 := Function.update m12 228 1
  let m14 := Function.update m13 240 0
  let m15 := Function.update m14 241 1
  let out := Function.update m15 242 260
  have trace : ControlTrace K trialSetupWrites m out := by
    unfold trialSetupWrites
    refine .next (x:=(W:ℤ)) (y:=0) (z:=(W:ℤ)) (congrArg some save.work) rfl
      (by simp [ControlWrite.copy,arithmetic]) (by simpa only [Int.natAbs_natCast] using hw) ?_
    refine .next (x:=(N:ℤ)) (y:=0) (z:=(N:ℤ))
      (by change some (m1 inputBaseReg)=some (N:ℤ)
          simpa [m1] using congrArg some save.base) rfl
      (by simp [ControlWrite.copy,arithmetic]) (by simpa only [Int.natAbs_natCast] using hn) ?_
    refine .next (x:=(L:ℤ)) (y:=1) (z:=(width:ℤ))
      (by change some (m2 inputLengthReg)=some (L:ℤ)
          simpa [m2,m1] using congrArg some save.length) rfl
      (by simp [width,trialCoeffWidth,arithmetic]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show width ≤ K by omega)
    refine .next (x:=2) (y:=(width:ℤ)) (z:=(slot:ℤ)) rfl
      (by change some (m3 185)=some (width:ℤ); simp [m3]) (by simp [arithmetic,slotEq]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show slot ≤ K by omega)
    refine .next (x:=(r:ℤ)) (y:=0) (z:=(r:ℤ))
      (by change some (m4 selectedReg)=some (r:ℤ)
          simpa [m4,m3,m2,m1] using congrArg some selected)
      rfl (by simp [ControlWrite.copy,arithmetic]) (by simpa only [Int.natAbs_natCast] using hr) ?_
    refine .next (x:=(r:ℤ)) (y:=(slot:ℤ)) (z:=(span:ℤ))
      (by change some (m5 189)=some (r:ℤ); simp [m5]) (by change some (m5 186)=some (slot:ℤ); simp [m5,m4])
      (by simp [arithmetic,span,trialSpan,slot]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show span ≤ K by omega)
    refine .next (x:=(N:ℤ)) (y:=0) (z:=(N:ℤ))
      (by change some (m6 inputBaseReg)=some (N:ℤ)
          simpa [m6,m5,m4,m3,m2,m1] using congrArg some save.base)
      rfl (by simp [ControlWrite.copy,arithmetic]) (by simpa only [Int.natAbs_natCast] using hn) ?_
    refine .next (x:=(L:ℤ)) (y:=0) (z:=(L:ℤ))
      (by change some (m7 inputLengthReg)=some (L:ℤ)
          simpa [m7,m6,m5,m4,m3,m2,m1] using congrArg some save.length)
      rfl (by simp [ControlWrite.copy,arithmetic]) (by simpa only [Int.natAbs_natCast] using hl) ?_
    refine .next (x:=(W:ℤ)) (y:=(slot:ℤ)) (z:=(a:ℤ))
      (by change some (m8 183)=some (W:ℤ); simp [m8,m7,m6,m5,m4,m3,m2,m1])
      (by change some (m8 186)=some (slot:ℤ); simp [m8,m7,m6,m5,m4]) (by simp [arithmetic,aEq]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show a ≤ K by omega)
    refine .next (x:=(a:ℤ)) (y:=(span:ℤ)) (z:=(b:ℤ))
      (by change some (m9 200)=some (a:ℤ); simp [m9]) (by change some (m9 194)=some (span:ℤ); simp [m9,m8,m7,m6])
      (by simp [arithmetic,bEq]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show b ≤ K by omega)
    refine .next (x:=(b:ℤ)) (y:=(span:ℤ)) (z:=(scratch:ℤ))
      (by change some (m10 201)=some (b:ℤ); simp [m10]) (by change some (m10 194)=some (span:ℤ); simp [m10,m9,m8,m7,m6])
      (by simp [arithmetic,scratchEq]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show scratch ≤ K by omega)
    refine .next (x:=(scratch:ℤ)) (y:=(span:ℤ)) (z:=(rhs:ℤ))
      (by change some (m11 202)=some (scratch:ℤ); simp [m11]) (by change some (m11 194)=some (span:ℤ); simp [m11,m10,m9,m8,m7,m6])
      (by simp [arithmetic,rhsEq]) ?_ ?_
    · simpa only [Int.natAbs_natCast] using (show rhs ≤ K by omega)
    refine ControlTrace.literal (by change 1 ≤ K; omega) ?_
    refine ControlTrace.literal (by simp) ?_
    refine ControlTrace.literal (by change 1 ≤ K; omega) ?_
    exact ControlTrace.literal (by change 260 ≤ K; omega) (.empty _)
  have loc : Occurs P pc trialSetupBlock := by
    intro i
    exact placement i.val (by simpa only [trialSetupCode_length,show trialSetupBlock.length=16 from rfl]
      using i.isLt)
  have regs : TrialSetupRegisters n r out := by
    constructor <;>
      simp [out,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,
        L,N,W,width,slot,span,a,b,scratch,rhs]
  exact ⟨out,controlTape_run P pc K trialSetupWrites m out loc trace safe,regs,trace.frame⟩

end AKS.IntProgram
end
