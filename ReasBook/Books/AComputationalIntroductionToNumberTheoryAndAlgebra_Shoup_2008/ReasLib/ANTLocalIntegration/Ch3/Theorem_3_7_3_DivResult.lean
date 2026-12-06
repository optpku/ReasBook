/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivCorrectCore
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_DivBudget
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM
theorem floor_output (a b : ℤ) (hb : b≠0) : QuoRem a b =
    (signed (asBool a != asBool b) (floorQMag a b),signed (asBool b) (floorRMag a b)) := by
  have h := quotient_remainder_of_words (asBool a) (asBool b) a.natAbs b.natAbs (Int.natAbs_pos.mpr hb)
  rwa [signed_value,signed_value] at h

theorem floor_words_fit (a b : ℤ) (hb : b≠0) :
    (floorQMag a b).size+2≤pairLength a b ∧ (floorRMag a b).size+2≤pairLength a b := by
  have p := Int.natAbs_pos.mpr hb
  have q : floorQMag a b≤a.natAbs+1 := by
    have k:=Nat.div_le_self a.natAbs b.natAbs
    unfold floorQMag;split <;> omega
  have r : floorRMag a b≤b.natAbs := by
    have k:=Nat.mod_lt a.natAbs p
    unfold floorRMag;split <;> omega
  have bnd : (floorQMag a b).size≤a.natAbs.size+1 := by
    apply Nat.size_le.mpr
    have k:=Nat.lt_size_self a.natAbs
    rw [pow_succ]
    have pos:=Nat.two_pow_pos a.natAbs.size
    omega
  have rsize := Nat.size_le_size r
  rw [pair_length,binaryDigits_length_eq_bitLength,binaryDigits_length_eq_bitLength]
  unfold bitLength
  omega
end Ch3.SignedArithmetic
end
