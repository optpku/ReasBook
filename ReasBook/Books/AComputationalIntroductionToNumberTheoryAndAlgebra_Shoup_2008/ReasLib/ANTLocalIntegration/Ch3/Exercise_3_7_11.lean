/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt

/-! # Exercise 3 7 11: source-faithful executable data and precise contracts. -/

@[expose] public section

open ANTLocal.IntRAM

namespace ANT.Ch3

/-- One actual array scan, reading a consecutive output bit per iteration.
The counter increments only when a bit is read and appended. -/
def shiftScan (digits : ℕ → ℕ) : ℕ → ℕ → List ℕ × ℕ
  | _, 0 => ([], 0)
  | start, count + 1 =>
      let tail := shiftScan digits (start + 1) count
      (digits start :: tail.1, tail.2 + 1)

/-- The runtime input is already a random-access digit array, as in the source. -/
def unsignedShiftArray (digits : Array ℕ) (s : ℕ) : List ℕ × ℕ :=
  if digits.size ≤ s then ([0], 1)
  else shiftScan (fun i ↦ digits[i]?.getD 0) s (digits.size - s)

/-- Here a names its supplied canonical binary array; toArray constructs the
mathematical input and is not charged as a preprocessing scan of the algorithm. -/
def unsignedShiftDigits (a s : ℕ) : List ℕ × ℕ :=
  unsignedShiftArray (binaryDigits a).toArray s

/-- Output correctness and genuine iteration count linear in output digits.
The source RAM treats the specified shift and array indexes as word values. -/
theorem unsigned_shift_scan (a s : ℕ) :
    Nat.ofDigits 2 (unsignedShiftDigits a s).1 = a / 2 ^ s ∧
    (unsignedShiftDigits a s).2 = (unsignedShiftDigits a s).1.length ∧
    (unsignedShiftDigits a s).2 ≤ bitLength (a / 2 ^ s) := by sorry

/-- Signed modification: round the magnitude up before applying a minus sign;
truncating the absolute-value shift and merely negating would be wrong. -/
def signedRightShift (a : ℤ) (s : ℕ) : ℤ :=
  if a < 0 then -((a.natAbs / 2 ^ s : ℕ) : ℤ) - (if a.natAbs % 2 ^ s = 0 then 0 else 1)
  else ((a.natAbs / 2 ^ s : ℕ) : ℤ)

theorem signed_right_shift_floor (a : ℤ) (s : ℕ) : signedRightShift a s = a / 2 ^ s := by sorry

end ANT.Ch3

end
