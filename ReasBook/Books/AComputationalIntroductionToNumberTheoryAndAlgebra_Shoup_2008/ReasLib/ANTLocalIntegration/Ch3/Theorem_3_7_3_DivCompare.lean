/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivRelocate
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.TwoSquaresMachine.SetupWords (combine_run_with_last)
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

structure DivCompared (a b : ℤ) (m : Memory) : Prop extends DivAreas a b m where
  numerator : NaturalWord m 259 (pairLength a b) a.natAbs
  divisor : NaturalWord m (divBank (pairLength a b) 1) (pairLength a b) b.natAbs
  binary : BinaryHeap (divBank (pairLength a b) 15) m
  blankHigh : ∀ i, divBank (pairLength a b) 4 ≤ i → i < divBank (pairLength a b) 15 → m i=0
  borrow : m carry=if a.natAbs < b.natAbs then 1 else 0

def setSpan := controlTape (copyWrites [(span,workWidth)])
def divCompare := seq setSpan (combine true numeratorBank divisorBank testBank)

theorem divCompare_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (loc : Occurs P pc divCompare) (ready : DivInput a b m) (safe : StoreBound B m)
    (space : divBank (pairLength a b) 15 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+18,z⟩ (4+15*pairLength a b) B ∧ DivCompared a b z := by
  let n := pairLength a b
  let v := divBank n 1
  let d := divBank n 3
  have len : 5 ≤ n := by have h := pair_length a b;change n = _ at h;omega
  change 259+15*n ≤ B at space
  obtain ⟨cfg,body⟩ := occurs_seq (a:=setSpan) loc rfl
  let mid := snapshotMemory m [(span,workWidth)] m
  obtain ⟨cp,frame⟩ := snapshotCopies_run P pc 128 B [(span,workWidth)] m cfg (by
    intro p hp;simp only [List.mem_singleton] at hp;subst p;decide) safe
  have keep (i : ℕ) (lo : 128 ≤ i) : mid i=m i := frame i (by simp [span];omega)
  have p1 : mid numeratorBank=(259:ℤ) := (keep _ (by decide)).trans (by simpa [divBank] using ready.banks (numeratorBank,0) (by simp [bankTable]))
  have p2 : mid divisorBank=(v:ℤ) := (keep _ (by decide)).trans (ready.banks (divisorBank,1) (by simp [bankTable]))
  have p3 : mid testBank=(d:ℤ) := (keep _ (by decide)).trans (ready.banks (testBank,3) (by simp [bankTable]))
  have pw : mid span=(n:ℤ) := by simpa [mid,snapshotMemory] using ready.count
  have left : NaturalWord mid 259 n a.natAbs := ready.numerator.transport fun i hi => keep _ (by omega)
  have right : NaturalWord mid v n b.natAbs := ready.divisor.transport fun i hi => keep _ (by dsimp [v,divBank];omega)
  obtain ⟨ticks,z,_,bound,run,bit,bits,save,_,_,atEvery,correct⟩ :=
    combine_run_with_last true P (pc+1) numeratorBank divisorBank testBank 259 v d n mid body
      (by decide) (by decide) (by decide) (by dsimp [numeratorBank,d,divBank];omega) (by dsimp [divisorBank,d,divBank];omega)
      (by dsimp [testBank,d,divBank];omega) (by decide) (by dsimp [v,divBank];omega) p1 p2 p3 pw
      (.inr (.inl (by dsimp [d,divBank];omega))) (.inr (.inl (by dsimp [v,d,divBank];omega))) left.binary right.binary
  have path : BoundedPath P ⟨pc+1,mid⟩ ⟨pc+18,z⟩ (3+15*n) B :=
    ⟨ticks,bound,run,atEvery B (bound_at_end cp) (by omega) (by dsimp [v,divBank];omega) (by dsimp [d,divBank];omega)⟩
  have untouched (i : ℕ) (lo : 128 ≤ i) (apart : i < d ∨ d+n ≤ i) : z i=m i :=
    (save i (by simp only [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry];omega) apart).trans (keep i lo)
  have zareas := ready.toDivAreas.keep (fun i lo hi => untouched i lo (.inl (by dsimp [d,divBank];omega)))
  refine ⟨z,boundedPath_mono (boundedPath_trans cp path) (by change 1+(3+15*n) ≤ 4+15*n;omega),⟨zareas,?_,?_,?_,?_,?_⟩⟩
  · exact ready.numerator.transport fun i hi => untouched _ (by omega) (.inl (by change i<n at hi;dsimp [d,divBank];omega))
  · exact ready.divisor.transport fun i hi => untouched _ (by dsimp [divBank];omega)
      (.inl (by change i<n at hi;change 259+1*n+i < d;dsimp [d,divBank];omega))
  · intro i lo hi
    by_cases inside : d ≤ i ∧ i < d+n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le inside.1
      rcases bits j (by omega) with h|h <;> rw [h] <;> decide
    · rw [untouched _ (by omega) (by omega)]
      exact ready.binary i lo hi
  · intro i lo hi
    rw [untouched _ (by change 259+4*n ≤ i at lo;omega) (.inr (by change 259+4*n ≤ i at lo;dsimp [d,divBank];omega))]
    exact ready.blank i (by change 259+2*n ≤ i;change 259+4*n ≤ i at lo;omega) hi
  · rw [left.value,right.value] at correct
    change wordValue z d n-2^n*z carry=(a.natAbs:ℤ)-b.natAbs at correct
    have range := inverseWord_range bits
    by_cases xy : a.natAbs < b.natAbs
    · rw [if_pos xy];rcases bit with h|h
      · rw [h,mul_zero,sub_zero] at correct;omega
      · exact h
    · rw [if_neg xy];rcases bit with h|h
      · exact h
      · rw [h,mul_one] at correct;omega
end Ch3.SignedArithmetic
