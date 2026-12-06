/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_5_OneDigitScan

/-!
# Remark 3.7.5: one-digit division (textbook p. 59)

The executable owner `oneDigitDivScan` follows the displayed descending loop and
returns quotient digits HIGH digit first. `Nat.ofDigits` reads LOW digit first;
therefore the numeric quotient below reverses the returned list. A scan boundary
after the high digits have been visited is modeled by scanning `a.drop i`, not
by scanning the low `length - i` digits of the original vector.

The source's O(k) uses its fixed-base RAM model (pp. 54–56). We instrument the
actual recursive scan with the number of loop iterations / QuoRem calls. A fixed
RAM translation has a constant setup cost and a constant instruction expansion
per iteration; the parameterized cost below counts these constants explicitly.
This is not a claim that arbitrary-precision natural division costs one bit
operation, nor an exact physical runtime. The range theorem ensures that every
arithmetic operand of the displayed loop is bounded by B² in the source model.
-/

public section

namespace Ch3

/-- A base-B input and a nonzero single-digit divisor. -/
structure OneDigitDivContract (B b0 k : Nat) (a : List Nat) : Prop where
  one_lt_base : 1 < B
  divisor_pos : 0 < b0
  divisor_lt_base : b0 ≤ B - 1
  digits_lt_base : ∀ i, i < a.length → a.getD i 0 < B

/-- Admissibility also records that the source size k is the input length. -/
def oneDigitDivScanNice (B b0 k : Nat) (a : List Nat) : Prop :=
  OneDigitDivContract B b0 k a ∧ a.length = k

/-- Correct numeric interpretation of the scan's high-digit-first output. -/
def oneDigitDivScanQuotientLE (B b0 : Nat) (a : List Nat) (hi : Nat) : Nat :=
  Nat.ofDigits B (oneDigitDivScan B b0 a.length a hi).1.reverse

/-- The register after processing the original high indices length-1,...,i. -/
def oneDigitDivScanRegisterHigh (B b0 : Nat) (i : Nat) (a : List Nat) : Nat :=
  (oneDigitDivScan B b0 (a.drop i).length (a.drop i) 0).2

/-- The same descending recursion, with a counter of the actual loop iterations
(and hence of calls to QuoRem); no counter update occurs in the base case. -/
def oneDigitDivScanMeasured (B b0 : Nat) : Nat → List Nat → Nat →
    (List Nat × Nat) × Nat
  | 0, _, hi => (([], hi), 0)
  | i + 1, a, hi =>
      let step := oneDigitDivScanStep B b0 hi (a.getD i 0)
      let tail := oneDigitDivScanMeasured B b0 i a step.2
      ((step.1 :: tail.1.1, tail.1.2), tail.2 + 1)

/-- Instrumentation leaves the actual output unchanged. -/
theorem oneDigitDivScanMeasured_output (B b0 i : Nat) (a : List Nat) (hi : Nat) :
    (oneDigitDivScanMeasured B b0 i a hi).1 = oneDigitDivScan B b0 i a hi := by
  sorry

/-- Exactly i iterations, and therefore i QuoRem calls, are executed. -/
theorem oneDigitDivScanMeasured_count (B b0 i : Nat) (a : List Nat) (hi : Nat) :
    (oneDigitDivScanMeasured B b0 i a hi).2 = i := by
  induction i generalizing hi with
  | zero => rfl
  | succ i ih => simp only [oneDigitDivScanMeasured, ih]

/-- Fixed RAM instruction expansion of the loop: setup includes initialization
and final output, and perIteration includes digit access, arithmetic, QuoRem,
assignment, and loop control. These are fixed constants, independent of k. -/
def oneDigitDivScanRAMCost (setup perIteration B b0 : Nat) (a : List Nat) : Nat :=
  setup + perIteration * (oneDigitDivScanMeasured B b0 a.length a 0).2

/-- Every adjacent register remains a proper remainder, each quotient entry is
one base-B digit, and tmp is below B². -/
theorem oneDigitDivScanStep_invariant {B b0 hi d : Nat}
    (hB : 1 < B) (hpos : 0 < b0) (hb : b0 < B)
    (hhi : hi < b0) (hd : d < B) :
    hi * B + d < b0 * B ∧ hi * B + d < B ^ 2 ∧
      (oneDigitDivScanStep B b0 hi d).2 < b0 ∧
      (oneDigitDivScanStep B b0 hi d).1 < B := by
  sorry

/-- The scan computes the source's quotient/remainder decomposition. -/
theorem OneDigitDivContract.correct_display {B b0 k : Nat} {a : List Nat}
    (h : OneDigitDivContract B b0 k a) (hk : 0 < k) (hlen : a.length = k) :
    Nat.ofDigits B a = b0 * oneDigitDivScanQuotientLE B b0 a 0 +
      oneDigitDivScanValue B b0 a.length a 0 := by
  sorry

/-- Exact quotient, reading the returned display-order list correctly. -/
theorem OneDigitDivContract.quotient_eq_div {B b0 k : Nat} {a : List Nat}
    (h : OneDigitDivContract B b0 k a) (hk : 0 < k) (hlen : a.length = k) :
    oneDigitDivScanQuotientLE B b0 a 0 = Nat.ofDigits B a / b0 := by
  sorry

/-- Exact remainder produced by the final register. -/
theorem OneDigitDivContract.remainder_eq_mod {B b0 k : Nat} {a : List Nat}
    (h : OneDigitDivContract B b0 k a) (hk : 0 < k) (hlen : a.length = k) :
    oneDigitDivScanValue B b0 a.length a 0 = Nat.ofDigits B a % b0 := by
  sorry

/-- The final remainder is strictly smaller than the divisor. -/
theorem OneDigitDivContract.remainder_lt {B b0 k : Nat} {a : List Nat}
    (h : OneDigitDivContract B b0 k a) (hk : 0 < k) (hlen : a.length = k) :
    oneDigitDivScanValue B b0 a.length a 0 < b0 := by
  sorry

/-- Every emitted quotient digit is a legal base-B digit, including any leading
zeroes allowed by the source. -/
theorem OneDigitDivContract.quotient_digits_lt_base {B b0 k : Nat} {a : List Nat}
    (h : OneDigitDivContract B b0 k a) (hlen : a.length = k) :
    ∀ q ∈ (oneDigitDivScanFull B b0 a).1, q < B := by
  sorry

/-- At every boundary the actual high-prefix scan has a proper remainder; if a
digit remains, its next tmp is below B². The boundary i=k is the initial hi=0,
and i=0 is the final remainder. -/
theorem OneDigitDivContract.invariant_registers {B b0 k : Nat} {a : List Nat}
    (h : OneDigitDivContract B b0 k a) (hlen : a.length = k) :
    ∀ i, i ≤ k →
      oneDigitDivScanRegisterHigh B b0 i a < b0 ∧
        (0 < i → oneDigitDivScanRegisterHigh B b0 i a * B +
          a.getD (i - 1) 0 < B ^ 2) := by
  sorry

/-- Source O(k) with its fixed implementation constants exposed. The bound is
linear for k≥1, and is tied to the instrumented executable loop. -/
theorem oneDigitDivScanRAMCost_linear (setup perIteration B b0 k : Nat)
    (a : List Nat) (hlen : a.length = k) (hk : 0 < k) :
    oneDigitDivScanRAMCost setup perIteration B b0 a ≤
      (setup + perIteration) * k := by
  sorry

/-- The original O(k) claim, for fixed base, divisor and instruction costs, on
any family of k-digit input vectors. No big-O conclusion is assumed. -/
theorem oneDigitDivScanCount_isBigO (setup perIteration B b0 : Nat)
    (a : Nat → List Nat) (hlen : ∀ k, (a k).length = k) :
    (fun k : Nat ↦ (oneDigitDivScanRAMCost setup perIteration B b0 (a k) : ℝ))
      =O[Filter.atTop] (fun k : Nat ↦ (k : ℝ)) := by
  sorry

/-- A literal RAM execution bound supplements the loop instrumentation. Base
and divisor are fixed source constants; the runtime input is the already-given
little-endian digit array with its length header. All input words are bounded
by the fixed base or the array length, so Raw does not hide a large integer. -/
theorem oneDigitDivScan_actual_RAM_linear (B b0 : ℕ) (hB : 1 < B)
    (hpos : 0 < b0) (hb : b0 < B) :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ a : List ℕ, 0 < a.length → (∀ digit ∈ a, digit < B) →
        ANTLocal.IntRAM.ComputesRawWithin program ((a.length : ℤ) :: a.map Int.ofNat)
          ((a.length : ℤ) ::
            (oneDigitDivScan B b0 a.length a 0).1.map Int.ofNat ++
            [((oneDigitDivScan B b0 a.length a 0).2 : ℤ)])
          (K * (a.length : ℝ)) C d := by sorry

end Ch3

end
