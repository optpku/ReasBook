/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivKernel
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision (divisorWidth)
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

def orderedDivision := seq orderedKernel (transferRemainder workingRemainder divisorWidth)
def shortDivision := transferRemainder numeratorBank firstWidth
def chooseDivision := twoWay .eq (reg carry) (imm 1) orderedDivision shortDivision

private theorem operandSize (x : ℤ) : x.natAbs < 2^(bitLength x) :=
  (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem chooseDivision_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc chooseDivision) (ready : DivCompared a b m) (positive : 0 < b.natAbs)
    (safe : StoreBound B m) (space : divBank (pairLength a b) 15 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+chooseDivision.length,z⟩ (13+6*pairLength a b+divRoundTime a b) B ∧
      PositiveQR a b z := by
  let n := pairLength a b
  have len : n=5+bitLength a+bitLength b := by simpa only [binaryDigits_length_eq_bitLength] using pair_length a b
  have eq : 13+6*n+divRoundTime a b=(11+6*n+divRoundTime a b)+2 := by omega
  change ∃ z, BoundedPath _ _ _ (13+6*n+divRoundTime a b) _ ∧ _
  rw [eq]
  apply twoWay_run P pc B _ m .eq (reg carry) (imm 1) (if a.natAbs < b.natAbs then 1 else 0) 1
    orderedDivision shortDivision _ loc (fun _ => rfl) (congrArg some ready.borrow) rfl safe
  · intro guard e site
    have order : b.natAbs ≤ a.natAbs := by by_contra! h;simp [comparison,h] at guard
    obtain ⟨kernel,wire⟩ := occurs_seq (a:=orderedKernel) site rfl
    obtain ⟨u,p,raw,width,bits,blank⟩ := orderedKernel_run P e B a b m kernel ready positive order safe space
    let r := a.natAbs%b.natAbs
    have cap : r.size ≤ n := by
      have h := Nat.size_le_size (Nat.mod_lt a.natAbs positive).le
      have hb : b.natAbs.size ≤ bitLength b := le_max_right _ _
      dsimp [r];omega
    obtain ⟨z,c,answer⟩ := transferRemainder_run P (e+90) B a b u workingRemainder divisorWidth (divBank n 2) r.size
      (by decide) (by decide) wire raw (raw.banks (workingRemainder,2) (by simp [bankTable])) width (fun i hi => bits i (by dsimp [r] at hi;omega))
      (Nat.lt_size_self r) cap (by dsimp [divBank];omega) (by change 259+2*n+r.size ≤ 259+4*n;omega)
      blank (bound_at_end p) space
    exact ⟨z,boundedPath_mono (boundedPath_trans p c) (by change (6+divRoundTime a b)+(5+6*n) ≤ _;omega),answer⟩
  · intro guard e site
    have order : a.natAbs < b.natAbs := by by_contra! h;simp [comparison,not_lt.mpr h] at guard
    have qword : NaturalWord m (divBank n 12) n (a.natAbs/b.natAbs) := by
      rw [Nat.div_eq_of_lt order]
      exact NaturalWord.zero (fun i hi => ready.blankHigh _ (by change 259+4*n ≤ 259+12*n+i;omega)
        (by change 259+12*n+i < 259+15*n;omega))
    have raw : RawQR a b m := ⟨ready.toDivAreas,ready.divisor,qword⟩
    obtain ⟨z,c,answer⟩ := transferRemainder_run P e B a b m numeratorBank firstWidth 259 (bitLength a)
      (by decide) (by decide) site raw (by simpa [divBank] using ready.banks (numeratorBank,0) (by simp [bankTable]))
      ready.leftWidth (fun i hi => by rw [Nat.mod_eq_of_lt order];exact ready.numerator.digits i (by change i < n;omega))
      (by rw [Nat.mod_eq_of_lt order];exact operandSize a) (by change bitLength a ≤ n;omega) (by decide)
      (by change 259+bitLength a ≤ 259+4*n;omega)
      (fun i hi => ready.blankHigh _ (by change 259+4*n ≤ 259+4*n+i;omega) (by change i < n at hi;change 259+4*n+i < 259+15*n;omega))
      safe space
    exact ⟨z,boundedPath_mono c (by change 5+6*n ≤ _;omega),answer⟩

def outputPortMoves : List (ℕ×ℕ) := [(operandA,numeratorBank),(operandB,divisorBank),(221,remainderBank),(resultBank,quotientBank)]
def finishQR := controlTape (copyWrites outputPortMoves)

theorem finishQR_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc finishQR) (ready : PositiveQR a b m) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+4,z⟩ 4 B ∧ DivisionWords a b z := by
  let z := snapshotMemory m outputPortMoves m
  have valid (p : ℕ×ℕ) (hp : p∈outputPortMoves) : p.1 < 232 ∧ 232 ≤ p.2 := by
    simp only [outputPortMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨p,frame⟩ := snapshotCopies_run P pc 232 B outputPortMoves m loc valid safe
  have keep (i : ℕ) (lo : 259 ≤ i) : z i=m i := frame _ (by simp [outputPortMoves,operandA,operandB,resultBank];omega)
  refine ⟨z,p,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (frame _ (by decide)).trans ready.count
  · simpa [z,snapshotMemory,outputPortMoves,operandA,operandB,resultBank,divBank] using ready.banks (numeratorBank,0) (by simp [bankTable])
  · simpa [z,snapshotMemory,outputPortMoves,operandA,operandB,resultBank] using ready.banks (divisorBank,1) (by simp [bankTable])
  · simpa [z,snapshotMemory,outputPortMoves,operandA,operandB,resultBank] using ready.banks (remainderBank,4) (by simp [bankTable])
  · simpa [z,snapshotMemory,outputPortMoves,operandA,operandB,resultBank] using ready.banks (quotientBank,12) (by simp [bankTable])
  · exact (frame _ (by decide)).trans ready.firstSign
  · exact (frame _ (by decide)).trans ready.secondSign
  · exact ready.divisor.transport (fun i _ => keep _ (by dsimp [divBank];omega))
  · exact ready.remainder.transport (fun i _ => keep _ (by dsimp [divBank];omega))
  · exact ready.quotient.transport (fun i _ => keep _ (by dsimp [divBank];omega))
end Ch3.SignedArithmetic
