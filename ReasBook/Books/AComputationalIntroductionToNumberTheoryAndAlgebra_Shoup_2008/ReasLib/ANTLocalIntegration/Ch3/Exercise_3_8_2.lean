/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_8_2_RightToLeft

/-!
# Exercise 3.8.2: right-to-left exponentiation by repeated squaring in `Z_n`

The source (Exercise 3.33) works in the residue ring `Z_n = ZMod n` with a base `α ∈ Z_n` and a
non-negative exponent `e`. The repeated-squaring algorithm presented in the text scans the bits of
`e` from left to right (high order to low order), i.e. it is mathlib's `npowBinRec` with the
correctness spec `npowBinRec.go_spec`. The exercise asks for an algorithm with the same complexity
that scans the bits `b 0, b 1, …, b (len e - 1)` of `e` from right to left (low order to high
order).

The reusable data owners live in `Ch3.Exercise_3_8_2_RightToLeft`: `rightToLeftPow`, the computed
value `β` of the low-order-to-high-order scan; `squareCount e = len e`, the number of squarings
`γ ← γ * γ`; and `multCount e`, the number of set bits of `e`, i.e. the conditional multiplications
`β ← β * γ` of the scan. The bit `b i` is `Nat.testBit e i`, the bit length `len e` is `Nat.size e`,
and the scan range is `List.range e.size`.

The labeled source-facing entry recorded here is the deliverable of the exercise: the right-to-left
algorithm computes `α ^ e` in `Z_n` and has the same complexity as the left-to-right one, namely at
most `len e` squarings and at most `len e` additional multiplications. The hypothesis `2 ≤ n` is the
nondegenerate reading of the source's "`n` a positive integer": it makes `ZMod n` nontrivial, so
that `α ^ e` is a genuine residue class.
-/

open Ch3.RightToLeftPow

public section

namespace Ch3

namespace RightToLeftPow

/-- Exercise 3.8.2: the right-to-left exponentiation-by-squaring algorithm computes `α ^ e` in
`Z_n` and has the same complexity as the left-to-right algorithm, i.e. at most `len e` squarings
`γ ← γ * γ` and at most `len e` additional multiplications `β ← β * γ`. Concretely, for `2 ≤ n`,
a base `α ∈ ZMod n` and an exponent `e`, the computed value `β = rightToLeftPow n α e` equals
`α ^ e` while the loop uses `squareCount e ≤ len e` squarings and `multCount e ≤ len e`
multiplications, scanning the bits of `e` from low order to high order. -/
theorem rightToLeftPow_eq_pow_and_cost (n : ℕ) (hn : 2 ≤ n) (α : ZMod n) (e : ℕ) :
    rightToLeftPow n α e = α ^ e ∧ squareCount e ≤ e.size ∧ multCount e ≤ e.size :=
  sorry


/-- A uniform bit-RAM bound for the right-to-left algorithm. -/
theorem right_to_left_power_time :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ (α : ZMod n) (e : ℕ),
        ANTLocal.IntRAM.ComputesWithin program [(n : ℤ), (α.val : ℤ), (e : ℤ)]
          [((rightToLeftPow n α e).val : ℤ)]
          ((K : ℝ) * (ANTLocal.IntRAM.bitLength e : ℝ) *
            (ANTLocal.IntRAM.bitLength n : ℝ) ^ 2) C d := by
  sorry

end RightToLeftPow

end Ch3

-- Canonical mathlib/project anchors for this item: the residue ring `Z_n`; mathlib's left-to-right
-- square-and-multiply `npowBinRec` together with its correctness spec `npowBinRec.go_spec`, whose
-- right-to-left counterpart is the owner of this item; the bit view `bits`/`testBit` and bit length
-- `size = len e` of a natural number; and the right-to-left primitives of the foundation.
#check ZMod
#check npowBinRec
#check npowBinRec.go_spec
#check Nat.bits
#check Nat.testBit
#check Nat.size
#check Ch3.RightToLeftPow.rightToLeftPow
#check Ch3.RightToLeftPow.squareCount
#check Ch3.RightToLeftPow.multCount
#check Ch3.RightToLeftPow.rightToLeftPow_def
#check Ch3.RightToLeftPow.squareCount_def
#check Ch3.RightToLeftPow.multCount_def
#check Ch3.RightToLeftPow.rightToLeftPow_eq_pow
#check Ch3.RightToLeftPow.squareCount_le
#check Ch3.RightToLeftPow.multCount_le
#check Ch3.RightToLeftPow.rightToLeftPow_eq_pow_and_cost

end
