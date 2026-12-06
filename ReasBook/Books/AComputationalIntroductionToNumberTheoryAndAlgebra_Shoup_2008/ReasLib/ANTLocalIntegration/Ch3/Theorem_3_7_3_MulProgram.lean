/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_MulCore
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def mulOrdered (neg : Bool) :=
  twoWay .le (reg firstWidth) (reg wordWidth) (mulLeaf true neg) (mulLeaf false neg)
def mulBody :=
  twoWay .eq (reg signA) (ind signAddress) (mulOrdered true) (mulOrdered false)
def mulBlock :=
  seq bootPair (seq (controlTape pointerWrites) (seq pairBlock (seq (controlTape mulSetup) mulBody)))

private theorem mulOrderedAccurate (neg : Bool) : accurate (mulOrdered neg) :=
  accurate_twoWay (mulLeaf_accurate true neg) (mulLeaf_accurate false neg)

theorem mul_accurate : accurate mulBlock :=
  accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl)
    (accurate_seq (fun _ => rfl) (accurate_seq (fun _ => rfl)
      (accurate_twoWay (mulOrderedAccurate true) (mulOrderedAccurate false)))))

private theorem ordered_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory) (neg : Bool)
    (loc : Occurs P pc (mulOrdered neg)) (ready : MulLayout a b m)
    (safe : StoreBound B m) (space : heapStart+4*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+(mulOrdered neg).length,z⟩ (600*(bitLength a*bitLength b)+2) B ∧
      outputMatches z [signed neg (a.natAbs*b.natAbs)] := by
  apply twoWay_run P pc B _ m .le (reg firstWidth) (reg wordWidth) (bitLength a) (bitLength b)
    (mulLeaf true neg) (mulLeaf false neg) _ loc (mulLeaf_accurate true neg) (congrArg some ready.widthA)
    (congrArg some ready.widthB) safe
  · intro guard e site
    have le : bitLength b ≤ bitLength a := by simp [comparison] at guard;omega
    exact mulLeaf_run P e B a b m true neg site ready le safe space
  · intro guard e site
    have le : bitLength a ≤ bitLength b := by simpa [comparison] using guard
    exact mulLeaf_run P e B a b m false neg site ready le safe space

private theorem signed_mul (x y : ℕ) (u v : Bool) :
    signed (u != v) (x*y)=signed u x * signed v y := by
  cases u <;> cases v <;> simp [signed]

private theorem mulBody_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc mulBody) (ready : MulLayout a b m)
    (safe : StoreBound B m) (space : heapStart+4*pairLength a b ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+mulBody.length,z⟩ (600*(bitLength a*bitLength b)+4) B ∧
      outputMatches z [a*b] := by
  have value : signed (asBool a != asBool b) (a.natAbs*b.natAbs)=a*b := by
    rw [signed_mul,signed_value,signed_value]
  change ∃ z, BoundedPath _ _ _ ((600*(bitLength a*bitLength b)+2)+2) _ ∧ _
  apply twoWay_run P pc B _ m .eq (reg signA) (ind signAddress) (signBit (asBool a)) (signBit (asBool b))
    (mulOrdered true) (mulOrdered false) _ loc (mulOrderedAccurate true) (congrArg some ready.signLeft) ready.readSign safe
  · intro guard e site
    have diff : (asBool a != asBool b)=true := by
      cases ha : asBool a <;> cases hb : asBool b <;> simp_all [comparison,signBit]
    obtain ⟨z,p,h⟩ := ordered_run P e B a b m true site ready safe space
    rw [diff] at value
    exact ⟨z,p,by simpa only [value] using h⟩
  · intro guard e site
    have same : (asBool a != asBool b)=false := by
      cases ha : asBool a <;> cases hb : asBool b <;> simp_all [comparison,signBit]
    obtain ⟨z,p,h⟩ := ordered_run P e B a b m false site ready safe space
    rw [same] at value
    exact ⟨z,p,by simpa only [value] using h⟩

/-- Physical signed multiplication at bit-width product cost, on every signed input. -/
theorem mulBlock_run (P : Program) (pc B : ℕ) (a b : ℤ) (loc : Occurs P pc mulBlock)
    (room : serialOffset (pairLength a b)+pairLength a b+1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,inputMemory [a,b]⟩ ⟨pc+mulBlock.length,z⟩
      (2000*(bitLength a*bitLength b)) B ∧ outputMatches z [a*b] := by
  let n := pairLength a b
  have space : heapStart+4*n ≤ B := by change serialOffset n+n+1 ≤ B at room;dsimp [serialOffset,heapStart] at *;omega
  obtain ⟨boot,rest⟩ := occurs_seq (a:=bootPair) loc rfl
  obtain ⟨prepare,rest⟩ := occurs_seq (a:=controlTape pointerWrites) rest rfl
  obtain ⟨readBoth,rest⟩ := occurs_seq (a:=pairBlock) rest rfl
  obtain ⟨widths,body⟩ := occurs_seq (a:=controlTape mulSetup) rest rfl
  obtain ⟨u,bp,input,first⟩ := bootPair_run P pc B a b boot room
  obtain ⟨v,pp,live,ptrs,sa⟩ := pointers_run P (pc+60) B u [a,b] prepare (bound_at_end bp) input
    (by change heapStart+2*n ≤ B;omega)
  obtain ⟨w,rp,data⟩ := readPrepared_run P (pc+60+4) B a b v readBoth live (bound_at_end pp) ptrs (sa.trans first)
  obtain ⟨j,sp,ready⟩ := mulSetup_run P (pc+60+4+23) B a b w widths data (bound_at_end rp) space
  obtain ⟨z,op,answer⟩ := mulBody_run P (pc+60+4+23+5) B a b j body ready (bound_at_end sp) space
  have full := boundedPath_trans bp (boundedPath_trans pp (boundedPath_trans rp (boundedPath_trans sp op)))
  have eq : pc+mulBlock.length=pc+60+4+23+5+mulBody.length := by
    change pc+(60+(4+(23+(5+mulBody.length))))=_
    omega
  rw [eq]
  refine ⟨z,boundedPath_mono full ?_,answer⟩
  have size : n=5+bitLength a+bitLength b := by simpa only [binaryDigits_length_eq_bitLength] using pair_length a b
  have bound := bootTicks_linear [a,b]
  change bootTicks [a,b] ≤ 14*n+17 at bound
  have ha : bitLength a ≤ bitLength a*bitLength b := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (bitLength a) (show 1 ≤ bitLength b from le_max_left _ _)
  have hb : bitLength b ≤ bitLength a*bitLength b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (bitLength b) (show 1 ≤ bitLength a from le_max_left _ _)
  have base : 1 ≤ bitLength a := le_max_left _ _
  simp only [binaryDigits_length_eq_bitLength]
  omega
end Ch3.SignedArithmetic
