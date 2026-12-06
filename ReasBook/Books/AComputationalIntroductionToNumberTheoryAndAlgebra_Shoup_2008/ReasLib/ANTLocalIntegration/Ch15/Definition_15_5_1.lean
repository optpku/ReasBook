/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Definition_15_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Definition_15_5_1_Setup

/-!
# Definition 15.5.1

In the simplified Algorithm SEF for the quadratic sieve one sets
`nTilde n := ⌊√n⌋` and forms the sieve polynomial
`polynomial n := (X + C (nTilde n)) ^ 2 - C (n : ℤ) ∈ ℤ[X]`.

Both pieces of concrete data are owned by the `QuadraticSieve` namespace introduced
together with the quadratic-sieve item; this file records the source-facing statement.
-/

open Polynomial

public section

/- Definition 15.5.1: the canonical owners of the sieve data, namely
`ñ := ⌊√n⌋` (`QuadraticSieve.nTilde`, identified with the real floor by
`QuadraticSieve.nTilde_floor`) and `F := (X + ñ)^2 - n ∈ ℤ[X]`
(`QuadraticSieve.polynomial`, with evaluation rule `QuadraticSieve.polynomial_apply`). -/
#check QuadraticSieve.nTilde
#check QuadraticSieve.nTilde_floor
#check QuadraticSieve.polynomial
#check QuadraticSieve.polynomial_apply
#check QuadraticSieve.nTilde_sq_le_int
#check QuadraticSieve.nTilde_succ_sq_gt
#check QuadraticSieve.polynomial_apply_floor

namespace QuadraticSieve

/-- Definition 15.5.1 (1): the sieve center is `ñ := ⌊√n⌋`, i.e. the floor of the real square
root of `n`; the integer-order characterization `ñ^2 ≤ n < (ñ + 1)^2` is recorded by
`nTilde_sq_le_int` and `nTilde_succ_sq_gt`. -/
theorem floor_sqrt_eq_nTilde (n : ℕ) : ⌊Real.sqrt n⌋ = nTilde n := sorry

/-- Definition 15.5.1 (2): the sieve polynomial is
`F := (X + ñ)^2 - n ∈ ℤ[X]`, with `ñ = ⌊√n⌋`. -/
theorem polynomial_eq_square_sub_n (n : ℕ) :
    polynomial n = ((X : ℤ[X]) + C (nTilde n)) ^ 2 - C (n : ℤ) := sorry

end QuadraticSieve

end
