/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivCompare
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication
open CRT.SerialIO CRT.BinaryMerge CRT.BitRAM
open ANT.Ch4.ExtendedEuclid (occurs_seq)

abbrev remWidthPort := 239
structure RawQR (a b : ℤ) (m : Memory) : Prop extends DivAreas a b m where
  divisor : NaturalWord m (divBank (pairLength a b) 1) (pairLength a b) b.natAbs
  quotient : NaturalWord m (divBank (pairLength a b) 12) (pairLength a b) (a.natAbs/b.natAbs)
structure PositiveQR (a b : ℤ) (m : Memory) : Prop extends RawQR a b m where
  remainder : NaturalWord m (divBank (pairLength a b) 4) (pairLength a b) (a.natAbs%b.natAbs)

def rememberWidth (reg : ℕ) := controlTape [ControlWrite.copy remWidthPort reg]
def transferRemainder (srcReg lenReg : ℕ) :=
  seq (rememberWidth lenReg) (stagedTransfer ⟨srcReg,remainderBank,remWidthPort⟩ false)

theorem transferRemainder_run (P : Program) (pc B : ℕ) (a b : ℤ) (m : Memory)
    (srcReg lenReg src count : ℕ) (port : 128 ≤ srcReg) (notTemp : srcReg≠remWidthPort)
    (loc : Occurs P pc (transferRemainder srcReg lenReg))
    (raw : RawQR a b m) (rd : m srcReg=(src:ℤ)) (ln : m lenReg=(count:ℤ))
    (source : ∀ i < count, m (src+i)=bit (a.natAbs%b.natAbs) i)
    (fits : a.natAbs%b.natAbs < 2^count) (cap : count ≤ pairLength a b)
    (low : 259 ≤ src) (separate : src+count ≤ divBank (pairLength a b) 4)
    (blank : ∀ i < pairLength a b, m (divBank (pairLength a b) 4+i)=0)
    (safe : StoreBound B m) (space : divBank (pairLength a b) 15 ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (5+6*pairLength a b) B ∧ PositiveQR a b z := by
  let n := pairLength a b
  change count ≤ n at cap
  let dest := divBank n 4
  let u := Function.update m remWidthPort (count:ℤ)
  have trace : ControlTrace B [ControlWrite.copy remWidthPort lenReg] m u := by
    apply ControlTrace.next (c:=ControlWrite.copy remWidthPort lenReg) (m:=m) (x:=(count:ℤ)) (y:=0) (z:=(count:ℤ))
      (congrArg some ln) rfl (by simp [ControlWrite.copy,arithmetic]) (ln ▸ safe lenReg) (.empty _)
  obtain ⟨init,body⟩ := occurs_seq (a:=rememberWidth lenReg) loc rfl
  have cfg := controlTape_run _ _ _ _ _ _ init trace safe
  have aPtr : u srcReg=(src:ℤ) := by simpa [u,Function.update_of_ne notTemp] using rd
  have rPtr : u remainderBank=(dest:ℤ) := by
    simpa [u,remWidthPort,remainderBank] using raw.banks (remainderBank,4) (by simp [bankTable])
  obtain ⟨z,p,copied,frame⟩ := stagedTransfer_run P (pc+1) src dest count B ⟨srcReg,remainderBank,remWidthPort⟩ u false body
    port (by change 128 ≤ 236;decide) (by change 128 ≤ 239;decide) aPtr rPtr (by simp [u]) low (by dsimp [dest,divBank];omega)
    (by change src+count ≤ 259+4*n at separate;change 259+15*n ≤ B at space;omega)
    (by dsimp [dest,divBank];change 259+15*n ≤ B at space;omega) (.inr separate) (bound_at_end cfg)
  have keep (i : ℕ) (high : 128 ≤ i) (off : i≠remWidthPort) (apart : i < dest ∨ dest+count ≤ i) : z i=m i :=
    (frame i high apart).trans (Function.update_of_ne off _ _)
  have controls : DivMeta a b z := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals apply (keep _ (by decide) (by decide) (.inl (by dsimp [dest,divBank,workWidth,firstWidth,wordWidth,signA,signB,clearCount];omega))).trans
    all_goals first | exact raw.count | exact raw.leftWidth | exact raw.rightWidth | exact raw.firstSign | exact raw.secondSign | exact raw.clearLength
  have areas : DivAreas a b z := by
    refine ⟨controls,fun p hp => (keep p.1 ?_ ?_ (.inl ?_)).trans (raw.banks p hp)⟩ <;>
      rcases p with ⟨r,k⟩ <;> simp [bankTable] at hp <;>
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | decide | dsimp [dest,divBank,numeratorBank,divisorBank,workingRemainder,testBank,remainderBank,quotientBank];omega
  refine ⟨z,boundedPath_mono (boundedPath_trans cfg p) (by change 1+(4+6*count) ≤ 5+6*n;omega),⟨⟨areas,?_,?_⟩,?_⟩⟩
  · exact raw.divisor.transport fun i hi => keep _ (by dsimp [divBank];omega)
      (by dsimp [divBank,remWidthPort];omega) (.inl (by change i<n at hi;change 259+1*n+i<259+4*n;omega))
  · exact raw.quotient.transport fun i hi => keep _ (by dsimp [divBank];omega)
      (by dsimp [divBank,remWidthPort];omega) (.inr (by change 259+4*n+count ≤ 259+12*n+i;omega))
  · refine ⟨fits.trans_le (Nat.pow_le_pow_right (by decide) cap),?_⟩
    intro i hi
    change z (dest+i)=_
    by_cases active : i < count
    · exact (copied i active).trans ((Function.update_of_ne (by dsimp [remWidthPort];omega : src+i≠remWidthPort) _ _).trans (source i active))
    · rw [keep _ (by dsimp [dest,divBank];omega) (by dsimp [dest,divBank,remWidthPort];omega) (.inr (by omega)),blank i hi,high_bit_zero fits (by omega)]
end Ch3.SignedArithmetic
