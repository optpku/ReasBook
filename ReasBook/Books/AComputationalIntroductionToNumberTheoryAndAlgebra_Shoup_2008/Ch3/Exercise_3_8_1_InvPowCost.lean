/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_8_2_RightToLeft

/-!
# Unit-inverse cost model for Exercise 3.8.1

Reusable primitive for the cost analysis of computing the inverse of a unit in `Z_p` by repeated
squaring at the exponent `p - 2` (source §3.4, Exercise 3.8.1). The source's `len p` is the
chapter's canonical bit length `Int.bitLength (p : ℤ)`; the loop schedule is the chapter's
repeated-squaring primitive `Ch3.RightToLeftPow`, whose `squareCount` and `multCount` count the
squarings `γ ← γ * γ` and the conditional multiplications `β ← β * γ` for a given exponent
directly, without any exponent reduction modulo `p - 1`.

The deterministic count `unitInvPowCost` charges, per loop operation at the exponent `p - 2`, one
multiplication in `Z_p` at cost `(len p)^2` (hiding the relative cost of a multiplication by `α` or
of a squaring), plus one residue addition per operation at cost `len p`, plus one addition for
accumulating the count.

This module never imports the source-facing target `Ch3.Exercise_3_8_1`.
-/

public section

namespace Ch3

/-- The modelled number of bit operations of computing `α ^ (p - 2)` by repeated squaring in `Z_p`:
one multiplicative operation per bit of the exponent `p - 2` and per set bit of `p - 2`, at cost
`(len p)^2` each, one residue addition per such operation at cost `len p`, and `1` further addition
for the count. Here `len p` is `Int.bitLength (p : ℤ)`, and the exponent is the source's `p - 2`,
with no reduction modulo `p - 1`. -/
def unitInvPowCost (p : ℕ) : ℕ :=
  let opCount := RightToLeftPow.squareCount (p - 2) + RightToLeftPow.multCount (p - 2)
  opCount * (Int.bitLength (p : ℤ)) ^ 2 + opCount * Int.bitLength (p : ℤ) + 1

/-- Unfolding of the cost owner `unitInvPowCost`: the per-bit multiplicative operations
`squareCount (p - 2) + multCount (p - 2)`, each charged `(len p)^2` for the multiplication and
`len p` for the accompanying residue addition, plus one final addition. -/
theorem unitInvPowCost_def (p : ℕ) :
    unitInvPowCost p =
      (RightToLeftPow.squareCount (p - 2) + RightToLeftPow.multCount (p - 2)) *
          (Int.bitLength (p : ℤ)) ^ 2 +
        (RightToLeftPow.squareCount (p - 2) + RightToLeftPow.multCount (p - 2)) *
          Int.bitLength (p : ℤ) +
        1 :=
  sorry

/-- The cost owner is bounded by a positive constant multiple of `(len p)^3`: the repeated-squaring
loop performs at most `2 * (len (p - 2) + 1)` multiplicative operations, each of cost
`O((len p)^2)` bit operations, so the total is `O((len p)^3)`. Stated with an explicit
constant. -/
theorem unitInvPowCost_le_cubic (p : ℕ) :
    unitInvPowCost p ≤ 9 * (Int.bitLength (p : ℤ)) ^ 3 :=
  sorry

end Ch3
