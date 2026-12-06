/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedBranches
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedPair
import Mathlib.Tactic
@[expose] public section
namespace Ch3.SignedArithmetic
open ANTLocal.IntRAM
theorem floor_magnitude_lower (a b : ℤ) (hb : b≠0) :
    a.natAbs/b.natAbs ≤ (QuoRem a b).1.natAbs := by
  have e := quotient_remainder_of_words (asBool a) (asBool b) a.natAbs b.natAbs
    (Int.natAbs_pos.mpr hb)
  rw [signed_value,signed_value] at e
  rw [e]
  have mag (sg : Bool) (n : ℕ) : (signed sg n).natAbs=n := by
    cases sg <;> simp only [signed, Bool.false_eq_true, if_false, if_true, Int.natAbs_neg, Int.natAbs_natCast]
  dsimp only
  rw [mag]
  omega

/-- Charge the linear input preparation, floor correction and two outputs,
together with every column of a restoring division, to the two source widths.
The case with zero quotient is included. -/
theorem signed_division_clock (H : ℕ) (a b : ℤ) (hb : b≠0) :
    H*(pairLength a b+1)+21+13*(b.natAbs.size+1)+
      (a.natAbs.size-b.natAbs.size+1)*(23+32*(b.natAbs.size+1)) ≤
      (12*H+512)*(bitLength b * bitLength (QuoRem a b).1) := by
  let x:=a.natAbs
  let d:=b.natAbs
  let D:=bitLength b
  let Q:=bitLength (QuoRem a b).1
  let t:=x.size-d.size+1
  have dp : 0<d := Int.natAbs_pos.mpr hb
  have Dp : 1≤D := le_max_left ..
  have Qp : 1≤Q := le_max_left ..
  have dsize : d.size=D := (max_eq_right (Nat.size_pos.mpr dp)).symm
  have qt : bitLength ((x/d:ℕ):ℤ) ≤ Q := by
    change max 1 (x/d).size ≤ max 1 (QuoRem a b).1.natAbs.size
    exact max_le_max_left _ (Nat.size_le_size (floor_magnitude_lower a b hb))
  have tc : t≤2*Q := by
    by_cases big : d≤x
    · have xpos : 0<x := dp.trans_le big
      have h:=(ANT.Ch4.euclidean_division_column_width x d dp big).2
      simp only [bitLength,Int.natAbs_natCast,max_eq_right (show 1 ≤ d.size from Nat.size_pos.mpr dp),
        max_eq_right (show 1 ≤ x.size from Nat.size_pos.mpr xpos)] at h
      change t ≤ 2*max 1 (x/d).size at h
      change max 1 (x/d).size ≤ Q at qt
      omega
    · have xs := Nat.size_le_size (Nat.le_of_not_ge big)
      dsimp [t]; omega
  have input : pairLength a b+1 ≤ 10*(D*Q) := by
    rw [pair_length,binaryDigits_length_eq_bitLength,binaryDigits_length_eq_bitLength]
    have xd : x.size ≤ d.size+t := by dsimp [t];omega
    have aa : bitLength a=max 1 x.size := rfl
    have dm : D≤D*Q := Nat.le_mul_of_pos_right _ Qp
    have qm : Q≤D*Q := Nat.le_mul_of_pos_left _ Dp
    change 5+bitLength a+D+1 ≤ _
    omega
  have us : 23+32*(d.size+1)≤87*D := by omega
  have cols := Nat.mul_le_mul tc us
  have dcharge : D≤D*Q := Nat.le_mul_of_pos_right _ Qp
  have hum := Nat.mul_le_mul_left H input
  change H*(pairLength a b+1)+21+13*(d.size+1)+t*(23+32*(d.size+1)) ≤ (12*H+512)*(D*Q)
  have comm : (2*Q)*(87*D)=174*(D*Q) := by ring
  rw [comm] at cols
  rw [show (12*H+512)*(D*Q)=12*(H*(D*Q))+512*(D*Q) by ring]
  rw [show H*(10*(D*Q))=10*(H*(D*Q)) by ring] at hum
  omega
end Ch3.SignedArithmetic
end
