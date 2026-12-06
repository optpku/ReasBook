/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposalState
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParameterSetup
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryPorts
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BinaryMerge SEFProduct
open CRT.BitRAM (regZero regOne regSeed)

def writes:List ControlWrite:=[
  ⟨196,.add,reg 258,imm 1⟩,
  ⟨197,.mul,reg 196,imm 2⟩,
  ⟨190,.add,imm 259,imm 0⟩,
  ⟨191,.add,reg 190,reg 197⟩,
  ⟨192,.add,reg 191,reg 197⟩,
  ⟨193,.add,reg 192,reg 197⟩,
  ⟨194,.add,reg 193,reg 197⟩,
  ⟨195,.add,reg 194,reg 197⟩,
  ⟨198,.mul,reg 196,imm 30⟩,
  ⟨198,.add,reg 198,imm 265⟩,
  ⟨201,.add,imm 259,imm 0⟩,
  ⟨240,.add,imm 0,imm 0⟩,
  ⟨241,.add,imm 1,imm 0⟩,
  ⟨242,.add,imm 260,imm 0⟩,
  ⟨27,.add,reg 220,imm 0⟩,
  ⟨28,.add,reg 198,imm 0⟩,
  ⟨203,.add,reg 195,reg 196⟩,
  ⟨204,.sub,reg 198,reg 203⟩,
  ⟨205,.sub,reg 195,reg 190⟩]

theorem ports_run (P:Program) (pc v y B:ℕ) (m:Memory)
    (loc:Occurs P pc (controlTape writes)) (nw:m 258=(v:ℤ)) (yv:m 220=(y:ℤ))
    (room:binaryStop (v+1) ≤ B) (yb:y ≤ B) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+19,z⟩ 19 B ∧ Ports z (v+1) ∧
      z 198=(binaryStop (v+1):ℤ) ∧ z 201=259 ∧ z 27=(y:ℤ) ∧
      z 28=(binaryStop (v+1):ℤ) ∧ z 203=((bank (v+1) 5+(v+1):ℕ):ℤ) ∧
      z 204=((binaryStop (v+1)-(bank (v+1) 5+(v+1)):ℕ):ℤ) ∧ z 205=((10*(v+1):ℕ):ℤ) ∧
      (∀i,259 ≤ i→z i=m i):=by
  let w:=v+1
  let m1:=Function.update m 196 ((w:ℕ):ℤ)
  let m2:=Function.update m1 197 ((2*w:ℕ):ℤ)
  let m3:=Function.update m2 190 ((259:ℕ):ℤ)
  let m4:=Function.update m3 191 ((bank w 1:ℕ):ℤ)
  let m5:=Function.update m4 192 ((bank w 2:ℕ):ℤ)
  let m6:=Function.update m5 193 ((bank w 3:ℕ):ℤ)
  let m7:=Function.update m6 194 ((bank w 4:ℕ):ℤ)
  let m8:=Function.update m7 195 ((bank w 5:ℕ):ℤ)
  let m9:=Function.update m8 198 ((30*w:ℕ):ℤ)
  let m10:=Function.update m9 198 ((binaryStop w:ℕ):ℤ)
  let m11:=Function.update m10 201 ((259:ℕ):ℤ)
  let m12:=Function.update m11 240 ((0:ℕ):ℤ)
  let m13:=Function.update m12 241 ((1:ℕ):ℤ)
  let m14:=Function.update m13 242 ((260:ℕ):ℤ)
  let m15:=Function.update m14 27 ((y:ℕ):ℤ)
  let m16:=Function.update m15 28 ((binaryStop w:ℕ):ℤ)
  let m17:=Function.update m16 203 ((bank w 5+w:ℕ):ℤ)
  let m18:=Function.update m17 204 ((binaryStop w-(bank w 5+w):ℕ):ℤ)
  let m19:=Function.update m18 205 ((10*w:ℕ):ℤ)
  have trace:ControlTrace B writes m m19:=by
    apply ControlTrace.next (x:=((v:ℕ):ℤ)) (y:=((1:ℕ):ℤ)) (z:=((w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 1) m1 m19
    apply ControlTrace.next (x:=((w:ℕ):ℤ)) (y:=((2:ℕ):ℤ)) (z:=((2*w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 2*w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 2) m2 m19
    apply ControlTrace.next (x:=((259:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((259:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 259 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 3) m3 m19
    apply ControlTrace.next (x:=((bank w 0:ℕ):ℤ)) (y:=((2*w:ℕ):ℤ)) (z:=((bank w 1:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change bank w 1 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 4) m4 m19
    apply ControlTrace.next (x:=((bank w 1:ℕ):ℤ)) (y:=((2*w:ℕ):ℤ)) (z:=((bank w 2:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change bank w 2 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 5) m5 m19
    apply ControlTrace.next (x:=((bank w 2:ℕ):ℤ)) (y:=((2*w:ℕ):ℤ)) (z:=((bank w 3:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change bank w 3 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 6) m6 m19
    apply ControlTrace.next (x:=((bank w 3:ℕ):ℤ)) (y:=((2*w:ℕ):ℤ)) (z:=((bank w 4:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change bank w 4 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 7) m7 m19
    apply ControlTrace.next (x:=((bank w 4:ℕ):ℤ)) (y:=((2*w:ℕ):ℤ)) (z:=((bank w 5:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change bank w 5 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 8) m8 m19
    apply ControlTrace.next (x:=((w:ℕ):ℤ)) (y:=((30:ℕ):ℤ)) (z:=((30*w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 30*w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 9) m9 m19
    apply ControlTrace.next (x:=((30*w:ℕ):ℤ)) (y:=((265:ℕ):ℤ)) (z:=((binaryStop w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change binaryStop w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 10) m10 m19
    apply ControlTrace.next (x:=((259:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((259:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 259 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 11) m11 m19
    apply ControlTrace.next (x:=((0:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((0:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 0 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 12) m12 m19
    apply ControlTrace.next (x:=((1:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((1:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 1 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 13) m13 m19
    apply ControlTrace.next (x:=((260:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((260:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change 260 ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 14) m14 m19
    apply ControlTrace.next (x:=((y:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((y:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change y ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 15) m15 m19
    apply ControlTrace.next (x:=((binaryStop w:ℕ):ℤ)) (y:=((0:ℕ):ℤ)) (z:=((binaryStop w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change binaryStop w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 16) m16 m19
    apply ControlTrace.next (x:=((bank w 5:ℕ):ℤ)) (y:=((w:ℕ):ℤ)) (z:=((bank w 5+w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> ring
    · change bank w 5+w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 17) m17 m19
    apply ControlTrace.next (x:=((binaryStop w:ℕ):ℤ)) (y:=((bank w 5+w:ℕ):ℤ)) (z:=((binaryStop w-(bank w 5+w):ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> omega
    · change binaryStop w-(bank w 5+w) ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    change ControlTrace B (writes.drop 18) m18 m19
    apply ControlTrace.next (x:=((bank w 5:ℕ):ℤ)) (y:=((259:ℕ):ℤ)) (z:=((10*w:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [ANTLocal.IntRAM.read,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,nw,yv,w,bank,binaryStop]
    · simp [arithmetic,w,bank,binaryStop] <;> omega
    · change 10*w ≤ B
      dsimp [w,bank,binaryStop] at room ⊢
      omega
    exact .empty _
  have path:=controlTape_run P pc B writes m m19 loc trace safe
  have frame (i:ℕ) (hi:259 ≤ i):m19 i=m i:=by
    apply trace.frame
    simp [writes];omega
  refine ⟨m19,by simpa only [writes,List.length_cons,List.length_nil,Nat.reduceAdd]using path,?_,?_,?_,?_,?_,?_,?_,?_,frame⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      interval_cases i <;>simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop]
    · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
    · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
    · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
    · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
    · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
  · simp [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,w,bank,binaryStop,regZero,regOne,regSeed]
end ANTLocal.Ch15.SEFEntryPorts
end
