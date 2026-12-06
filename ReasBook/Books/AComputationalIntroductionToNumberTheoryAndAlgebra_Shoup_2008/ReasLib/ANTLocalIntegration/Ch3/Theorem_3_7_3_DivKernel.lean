/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivCopy
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4 ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.AdaptiveDivision (PaddedBits RoundReady TripleBanks scanRemainder scanDivisor scanNumerator numeratorWidth divisorWidth bitLength_nat_pos reducedSeed_quotient_fits)
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def divRoundTime (a b : ℤ) :=
  21+13*(b.natAbs.size+1)+(a.natAbs.size-b.natAbs.size+1)*(23+32*(b.natAbs.size+1))
def divCoreTime (a b : ℤ) := 300*(pairLength a b+1)+divRoundTime a b

def recordingMoves : List (ℕ×ℕ) := [(scanRemainder,workingRemainder),(scanDivisor,divisorBank),
  (scanNumerator,numeratorBank),(numeratorWidth,firstWidth),(divisorWidth,wordWidth),(quotientBaseReg,quotientBank)]

def orderedKernel := seq (controlTape (copyWrites recordingMoves)) recordingBlock

theorem orderedKernel_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc orderedKernel) (ready : DivCompared a b m) (positive : 0 < b.natAbs)
    (order : b.natAbs ≤ a.natAbs) (safe : StoreBound B m) (space : divBank (pairLength a b) 15 ≤ B) :
    let n := pairLength a b
    let r := a.natAbs%b.natAbs
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+90,z⟩ (6+divRoundTime a b) B ∧ RawQR a b z ∧
      z divisorWidth=(r.size:ℤ) ∧ PaddedBits z (divBank n 2) r ∧
      (∀ i < n, z (divBank n 4+i)=0) := by
  let n := pairLength a b
  let x := a.natAbs
  let d := b.natAbs
  let rem := divBank n 2
  let div := divBank n 1
  let q := divBank n 12
  let t := x.size-d.size+1
  have nlen : n=5+bitLength a+bitLength b := by simpa only [binaryDigits_length_eq_bitLength] using pair_length a b
  have xsize : bitLength a=x.size := max_eq_right (Nat.size_pos.mpr (positive.trans_le order))
  have dsize : bitLength b=d.size := max_eq_right (Nat.size_pos.mpr positive)
  have tcap : t ≤ n := by dsimp [t];omega
  obtain ⟨setup,core⟩ := occurs_seq (a:=controlTape (copyWrites recordingMoves)) loc rfl
  let u := snapshotMemory m recordingMoves m
  have form (p : ℕ×ℕ) (hp : p∈recordingMoves) : p.1 < 128 ∧ 128 ≤ p.2 := by
    simp only [recordingMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pre,fr⟩ := snapshotCopies_run P pc 128 B recordingMoves m setup form safe
  have keep (i : ℕ) (hi : 128 ≤ i) : u i=m i := by
    apply fr
    simp [recordingMoves,scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth,quotientBaseReg];omega
  have original : u scanNumerator=(259:ℤ) := by simpa [u,snapshotMemory,recordingMoves,scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth,quotientBaseReg,divBank] using ready.banks (numeratorBank,0) (by simp [bankTable])
  have dv : u scanDivisor=(div:ℤ) := by simpa [u,snapshotMemory,recordingMoves,scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth,quotientBaseReg] using ready.banks (divisorBank,1) (by simp [bankTable])
  have rptr : u scanRemainder=(rem:ℤ) := by simpa [u,snapshotMemory,recordingMoves,scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth,quotientBaseReg] using ready.banks (workingRemainder,2) (by simp [bankTable])
  have xw : u numeratorWidth=(x.size:ℤ) := by simpa [u,snapshotMemory,recordingMoves,numeratorWidth,divisorWidth,quotientBaseReg,xsize] using ready.leftWidth
  have dw : u divisorWidth=(d.size:ℤ) := by simpa [u,snapshotMemory,recordingMoves,numeratorWidth,divisorWidth,quotientBaseReg,dsize] using ready.rightWidth
  have qptr : u quotientBaseReg=(q:ℤ) := by simpa [u,snapshotMemory,recordingMoves] using ready.banks (quotientBank,12) (by simp [bankTable])
  have data : RoundReady u rem div 259 x d := by
    refine ⟨rptr,dv,original,xw,dw,?_,?_⟩
    · intro i hi;exact (keep _ (by omega)).trans (ready.numerator.digits i (by change i < n;omega))
    · intro i hi;exact (keep _ (by dsimp [div,divBank];omega)).trans (ready.divisor.digits i (by change i < n;omega))
  have banks : TripleBanks rem div 259 n := by constructor <;> (try dsimp [rem,div,divBank]) <;> omega
  have window : BankWindow rem div 259 n := by constructor <;> (try dsimp [rem,div,divBank]) <;> omega
  have binary : BinaryHeap (divBank n 15) u := fun i lo hi => by rw [keep _ (by omega)];exact ready.binary i lo hi
  obtain ⟨z,run,next,_,_,_,_,_,_,digits,frame⟩ := recording_round P (pc+6) rem div 259 n B x d u core
    banks window data positive order (by omega) qptr space binary (bound_at_end pre)
  have outside (i : ℕ) (hi : 128 ≤ i) (r0 : i < rem ∨ rem+n ≤ i) (q0 : i < q ∨ q+t ≤ i) : z i=m i :=
    (frame i (by omega) (by dsimp [quotientWritePtr];omega) r0 q0).trans (keep i hi)
  have areas := ready.toDivAreas.keep (fun i lo hi => outside i lo (.inl (by dsimp [rem,divBank];omega)) (.inl (by dsimp [q,divBank];omega)))
  have qfits : x/d < 2^t := by
    have reduced := (euclidean_division_column_width x d positive order).1
    rw [bitLength_nat_pos x (positive.trans_le order),bitLength_nat_pos d positive] at reduced
    exact (reducedSeed_quotient_fits reduced).2
  have qraw : NaturalWord z q n (x/d) := by
    refine ⟨qfits.trans_le (Nat.pow_le_pow_right (by decide) tcap),?_⟩
    intro i hi
    by_cases bitIn : i < t
    · exact digits i bitIn
    · rw [outside _ (by dsimp [q,divBank];omega) (.inr (by dsimp [q,rem,divBank];omega)) (.inr (by omega)),
        ready.blankHigh _ (by change 259+4*n ≤ q+i;dsimp [q,divBank];omega)
          (by change q+i < 259+15*n;dsimp [q,divBank];omega),high_bit_zero qfits (by omega)]
  refine ⟨z,boundedPath_trans pre run,⟨areas,?_,qraw⟩,next.divWidth,next.divisor,?_⟩
  · exact ready.divisor.transport fun i hi => outside _ (by dsimp [divBank];omega)
      (.inl (by change i < n at hi;change 259+1*n+i < rem;dsimp [rem,divBank];omega))
      (.inl (by change i < n at hi;change 259+1*n+i < q;dsimp [q,divBank];omega))
  · intro i hi
    change i < n at hi
    have atR : 259+4*n+i ≥ rem+n := by dsimp [rem,divBank];omega
    have atQ : 259+4*n+i < q := by dsimp [q,divBank];omega
    change z (259+4*n+i)=0
    rw [outside _ (by change 128 ≤ 259+4*n+i;omega) (.inr atR) (.inl atQ)]
    exact ready.blankHigh _ (by change 259+4*n ≤ 259+4*n+i;omega) (by change 259+4*n+i < 259+15*n;omega)
end Ch3.SignedArithmetic
