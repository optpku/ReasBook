/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFGcdSetup
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision (scanNumerator numeratorWidth PaddedBits canonicalGcdOutput canonicalGcdOutput_checked)
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly (Block)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BinaryMerge

def rejectWrites:List ControlWrite:=[.literal 0 1,.literal 1 1,.literal 2 1,.literal 3 1]
def rejectBlock:Block:=controlTape rejectWrites

theorem reject_run (P:Program) (pc B:ℕ) (m:Memory) (loc:Occurs P pc rejectBlock)
    (positive:0<B) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+4,z⟩ 4 B ∧ outputMatches z [-1]:=by
  let z:=Function.update (Function.update (Function.update (Function.update m 0 1) 1 1) 2 1) 3 1
  have trace:ControlTrace B rejectWrites m z:=
    ControlTrace.literal (by change 1 ≤ B;omega) (ControlTrace.literal (by change 1 ≤ B;omega)
      (ControlTrace.literal (by change 1 ≤ B;omega) (ControlTrace.literal (by change 1 ≤ B;omega) (.empty _))))
  refine ⟨z,controlTape_run P pc B rejectWrites m z loc trace safe,?_⟩
  intro i hi
  have small:i<4:=by simpa [serialize,serializeInteger,binaryDigits]using hi
  interval_cases i <;>norm_num [z,serialize,serializeInteger,binaryDigits]

/-- The final natural-word encoder is an actual copy-and-header program,
with both its running time and every intermediate register controlled. -/
theorem gcd_encode_run (P:Program) (pc a g w B:ℕ) (m:Memory) (loc:Occurs P pc canonicalGcdOutput)
    (alo:259 ≤ a) (ahi:a ≤ 259+4*w) (ptr:m scanNumerator=(a:ℤ))
    (width:m numeratorWidth=(g.size:ℤ)) (digits:PaddedBits m a g)
    (size:g.size ≤ 2*w) (hw:0<w) (room:binaryStop w ≤ B) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+14,z⟩ (10+10*w) B ∧ outputMatches z [(g:ℤ)]:=by
  have bits:bitLength (g:ℤ) ≤ 2*w:=by unfold bitLength;simp only [Int.natAbs_natCast];omega
  obtain ⟨z,path,out⟩:=canonicalGcdOutput_checked P pc a g m loc (by omega) ptr width digits B safe
    (by dsimp [binaryStop]at room;omega)
  refine ⟨z,?_,out⟩
  apply boundedPath_mono path
  omega
end ANTLocal.Ch15.SEFProduct
end
