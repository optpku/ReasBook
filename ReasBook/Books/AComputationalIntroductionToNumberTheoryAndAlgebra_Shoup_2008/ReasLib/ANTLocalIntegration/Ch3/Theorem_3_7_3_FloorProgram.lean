/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivCorrection
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivPrint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivResult
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_ProductHalt
@[expose] public section
namespace Ch3.SignedArithmetic
open ANT.Ch4 ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.SerialIO ANT.Ch4.InverseMachine
open ANTLocal.RandomIntRAM (deterministicCode)

def floorBlock := seq divCore (seq floorCorrection outputDivision)

theorem floorBlock_computes (a b : ℤ) (hb : b≠0) :
    ComputesWithin (deterministicCode (floorBlock.emit 0)) [a,b] [(QuoRem a b).1,(QuoRem a b).2]
      ((6513:ℝ)*bitLength b*bitLength (QuoRem a b).1) 17000 1 := by
  let n:=pairLength a b
  have tape : accurate floorBlock := accurate_seq divCore_accurate (accurate_seq floorCorrection_accurate outputDivision_accurate)
  apply product_time_computes floorBlock tape 6512 a b _ (bitLength b) (bitLength (QuoRem a b).1)
      (Nat.le_max_left ..) (Nat.le_max_left ..)
  intro P pc B loc room
  obtain ⟨division,tail⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=divCore) loc (divCore_accurate _)
  obtain ⟨correction,display⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=floorCorrection) tail (floorCorrection_accurate _)
  obtain ⟨u,p1,vu⟩ := divCore_run P pc B a b hb division room
  have available : divBank n 16+2*n+8 ≤ B := by
    change serialOffset n+n+1≤B at room
    dsimp [divBank,serialOffset] at *;omega
  obtain ⟨t,p2,v⟩ := floorCorrection_run P (pc+divCore.length) B a b u hb correction vu
    (bound_at_end p1) (by change divBank n 16≤B;omega)
  obtain ⟨qfit,rfit⟩ := floor_words_fit a b hb
  obtain ⟨z,p3,data⟩ := outputDivision_run P (pc+divCore.length+floorCorrection.length)
    n (floorQMag a b) (floorRMag a b) (divBank n 12) (divBank n 4) B t
    (asBool a) (asBool b) display v.width v.quotientAddress v.remAddress v.quotient v.remainder
    (by dsimp [divBank];omega) (by dsimp [divBank];omega)
    (by dsimp [divBank];omega) (by dsimp [divBank];omega) qfit rfit v.signLeft v.signRight
    (bound_at_end p2) available
  refine ⟨z,?_,?_⟩
  · have combined := boundedPath_trans (boundedPath_trans p1 p2) p3
    have cost := signed_division_clock 500 a b hb
    have clock : (divCoreTime a b+(27+42*n))+(113+35*n) ≤
        6512*(bitLength b*bitLength (QuoRem a b).1) := by
      dsimp only [divCoreTime,divRoundTime,n]
      omega
    simpa only [floorBlock,seq,Nat.add_assoc] using boundedPath_mono combined clock
  · rw [floor_output a b hb]
    exact data
end Ch3.SignedArithmetic
end
