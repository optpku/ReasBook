/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_8_1_InvPowCost
public import Mathlib.Data.ZMod.Units

/-!
# Exercise 3.8.1: computing multiplicative inverses in `Z_p` by repeated squaring

Source (§3.4). Suppose we are given a prime `p` and an element `α ∈ Z_p^*`. By Euler's theorem
(Theorem 2.13) we have `α ^ (p - 1) = 1`, and multiplying by `α⁻¹` gives
`α ^ (p - 2) = α⁻¹`. Hence
`α⁻¹` can be computed by the repeated-squaring algorithm as `α ^ (p - 2)`, in time
`O(len p ^ 3)`; an even faster Euclid-based method is developed in the next chapter.

Translation used here. The source's `Z_p^*` is the unit group `(ZMod p)ˣ` and primality is the
canonical hypothesis `[Fact p.Prime]`. The exponent is the source's `p - 2`, with natural number
subtraction: at `p = 2` it is `0`, and the identity stays correct in the trivial unit group
`(ZMod 2)ˣ`. The repeated-squaring computation is `npowBinRec` (mathlib's left-to-right
square-and-multiply), and the cost clause is recorded through the explicit bit-operation count
`Ch3.unitInvPowCost`, which charges the loop at exponent `p - 2` directly (see
`Ch3/Exercise_3_8_1_InvPowCost.lean`); it is not the reduced-exponent model `Ch3.totalCost`
of §3.4, and it makes no claim about an unformalized wall-clock runtime.

Statements only; every proof body is `:= sorry`.
-/

namespace ZMod.Units

public section

/-- Exercise 3.8.1 (1): for a prime `p` and a unit `α ∈ (ZMod p)ˣ`, Euler's theorem gives
`α ^ (p - 1) = 1`, and multiplying by `α⁻¹` gives `α ^ (p - 2) = α⁻¹`. -/
theorem inv_eq_pow_prime_sub_two {p : ℕ} [hp : Fact p.Prime] (α : (ZMod p)ˣ) :
    α ^ (p - 2) = α⁻¹ :=
  sorry

/-- Companion of Exercise 3.8.1 (1): residue-level form — for a prime `p`, the power
`α ^ (p - 2)`
has the same underlying residue in `Z_p` as the inverse unit `α⁻¹`. -/
theorem val_inv_eq_pow_prime_sub_two {p : ℕ} [hp : Fact p.Prime] (α : (ZMod p)ˣ) :
    α.val ^ (p - 2) = (α⁻¹).val :=
  sorry

end

end ZMod.Units

namespace Ch3

public section

/-- Companion of Exercise 3.8.1: correctness of the repeated-squaring computation of the inverse —
`npowBinRec` at the source's exponent `p - 2` returns exactly the power `α ^ (p - 2)` in the unit
group `(ZMod p)ˣ`, so it computes `α⁻¹` by Exercise 3.8.1 (1). -/
theorem npowBinRec_inv_pow_eq {p : ℕ} [hp : Fact p.Prime] (α : (ZMod p)ˣ) :
    npowBinRec (p - 2) α = α ^ (p - 2) :=
  sorry

/-- Exercise 3.8.1 (2): for a prime `p`, computing `α⁻¹` by raising `α ∈ Z_p^*` to the power
`p - 2`
with repeated squaring runs within a constant multiple of `(len p)^3` bit operations, where `len p`
is the chapter's bit length `Int.bitLength (p : ℤ)` and the cost is the explicit count
`unitInvPowCost p`. This records the source's `O(len p ^ 3)` bound for the operation-count model. -/
theorem invPowCostIsCubic {p : ℕ} [hp : Fact p.Prime] :
    ∃ C : ℕ, 0 < C ∧ unitInvPowCost p ≤ C * (Int.bitLength (p : ℤ)) ^ 3 :=
  sorry


/-- A single program computes the inverse for every prime and unit, by repeated squaring. -/
theorem prime_unit_inverse_cubic :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime] (α : (ZMod p)ˣ),
        ANTLocal.IntRAM.ComputesWithin program [(p : ℤ), (α.val.val : ℤ)]
          [((α⁻¹).val.val : ℤ)] ((K : ℝ) * (ANTLocal.IntRAM.bitLength p : ℝ) ^ 3) C d := by
  sorry

end

end Ch3

-- Canonical anchors for this item: the Euler/Fermat input, the project's unit-group Euler theorem,
-- mathlib's left-to-right square-and-multiply, and the chapter's repeated-squaring and
-- length owners.
#check ZMod.units_pow_card_sub_one_eq_one
#check ZMod.Units.pow_totient_eq_one
#check npowBinRec
#check Int.bitLength
#check Ch3.RightToLeftPow.squareCount
#check Ch3.RightToLeftPow.multCount
#check Ch3.unitInvPowCost
#check Ch3.unitInvPowCost_le_cubic
