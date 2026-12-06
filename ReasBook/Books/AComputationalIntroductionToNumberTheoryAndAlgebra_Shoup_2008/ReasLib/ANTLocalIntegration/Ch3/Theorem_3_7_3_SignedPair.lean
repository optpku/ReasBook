/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedPointers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedRead
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedBoot
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM

def pairLength (a b : ℤ) := (serialize [a,b]).length
theorem pair_length (a b : ℤ) :
    pairLength a b=5+(binaryDigits a.natAbs).length+(binaryDigits b.natAbs).length := by
  simp [pairLength,serialize,serializeInteger];omega

structure UnsignedBuffers (a b : ℤ) (m : Memory) : Prop where
  ptr : PairPointers m (pairLength a b)
  first : NaturalWord m heapStart (pairLength a b) a.natAbs
  second : NaturalWord m (heapStart+pairLength a b) (pairLength a b) b.natAbs
  signLeft : m signA=if a < 0 then 1 else 0
  archivedSign : m (serialOffset (pairLength a b)+3+(binaryDigits a.natAbs).length)=if b < 0 then 1 else 0
  cursor : m sourceCursor=((serialOffset (pairLength a b)+pairLength a b+1:ℕ):ℤ)
  secondWidth : m wordWidth=((binaryDigits b.natAbs).length:ℤ)

theorem readPrepared_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc pairBlock) (live : InputReady [a,b] m) (safe : StoreBound B m)
    (ptr : PairPointers m (pairLength a b)) (sign : m signA=if a < 0 then 1 else 0) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+23,z⟩ (6*(binaryDigits a.natAbs).length+
      6*(binaryDigits b.natAbs).length+13) B ∧ UnsignedBuffers a b z := by
  let n := pairLength a b
  let wa := (binaryDigits a.natAbs).length
  let wb := (binaryDigits b.natAbs).length
  let D := serialOffset n
  have size : n=5+wa+wb := pair_length a b
  have heap : heapStart+3*n < D := by dsimp [D,serialOffset,heapStart];omega
  obtain ⟨z,path,_,w,rest,digitsA,digitsB,frame⟩ := read_signed_pair_run P pc 210 211
    (D+1) heapStart (heapStart+n) B a b [] m (pairBlock_located loc)
    (by decide) (by decide) (by decide) (by decide) ptr.left ptr.right (by decide)
    (by dsimp [heapStart];omega) (by change heapStart+wa ≤ D+1;omega)
    (by change heapStart+n+wb ≤ D+1;omega) (.inl (by change heapStart+wa ≤ heapStart+n;omega))
    live.remaining safe
  have bank (i : ℕ) (lo : 210 ≤ i) (hi : i < 246) (diff : i ≠ 212) : z i=m i :=
    frame i (readControl_bank lo hi) diff (.inl (by dsimp [heapStart];omega)) (.inl (by dsimp [heapStart];omega))
  have outside (i : ℕ) (lo : heapStart ≤ i) (oa : i < heapStart ∨ heapStart+wa ≤ i)
      (ob : i < heapStart+n ∨ heapStart+n+wb ≤ i) : z i=m i :=
    frame i (readControl_below (by dsimp [heapStart] at lo;omega)) (by dsimp [heapStart] at lo;change i ≠ 212;omega) oa ob
  have zero (i : ℕ) (lo : heapStart ≤ i) (hi : i < D) (oa : i < heapStart ∨ heapStart+wa ≤ i)
      (ob : i < heapStart+n ∨ heapStart+n+wb ≤ i) : z i=0 := by
    rw [outside i lo oa ob]
    exact live.zeroHeap i (by dsimp [heapStart] at lo;omega) (by change i < D+2;omega)
  refine ⟨z,path,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,w⟩⟩
  · exact (bank _ (by decide) (by decide) (by decide)).trans ptr.left
  · exact (bank _ (by decide) (by decide) (by decide)).trans ptr.right
  · exact (bank _ (by decide) (by decide) (by decide)).trans ptr.width
  · exact (bank _ (by decide) (by decide) (by decide)).trans ptr.dest
  · apply decoded_naturalWord (by change wa ≤ n;omega) digitsA
    intro i above below
    change wa ≤ i at above
    change i < n at below
    exact zero _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  · apply decoded_naturalWord (by change wb ≤ n;omega) digitsB
    intro i above below
    change wb ≤ i at above
    change i < n at below
    exact zero _ (by omega) (by omega) (.inr (by omega)) (.inr (by omega))
  · exact (bank _ (by decide) (by decide) (by decide)).trans sign
  · change z (D+3+wa)=_
    rw [outside _ (by omega) (.inr (by omega)) (.inr (by omega)),show D+3+wa=D+(3+wa) by omega]
    exact (live.image (3+wa) (by omega) (by change 3+wa < n;omega)).trans (inputMemory_pair_b_sign a b)
  · change z sourceCursor=((D+n+1:ℕ):ℤ)
    have h := rest.cursor
    change z sourceCursor=((D+1+4+wa+wb+1:ℕ):ℤ) at h
    rwa [show D+1+4+wa+wb+1=D+n+1 by omega] at h
end Ch3.SignedArithmetic
