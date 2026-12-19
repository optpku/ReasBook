/-
Authors: Yankun Wang
-/

module

import Init

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Multiplicative
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Example_2_1_3_MuStar
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Example_2_1_3_TupleGCD
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Example_2_1_3_TupleLCM

public section

/-!
# Example 2.1.3: examples of multiplicative functions

The fixed-arity gcd and lcm functions live in `Ch2/Example_2_1_3_TupleGCD.lean`
and `Ch2/Example_2_1_3_TupleLCM.lean`; the paper's function
`muStar n = (-1) ^ ω(n)` and its multiplicativity live in
`Ch2/Example_2_1_3_MuStar.lean`.  This file records the transposed one-variable
examples Möbius `μ`, divisor `τ = σ 0`, and Euler totient `φ` as multiplicativity
statements for `ArithmeticFunction.IsMultiplicative`.  The degree-one reading in
Definition 2.1.1's `r`-variable predicate is available through the bridge
`MultiplicativeTuple.ofArithmeticFunction_isMultiplicative_iff`, not repeated here.
-/

namespace MultiplicativeTuple

/-- Example 2.1.3. The function `muStar n = (-1) ^ ω(n)` is multiplicative. -/
public theorem isMultiplicative_muStar :
    ArithmeticFunction.IsMultiplicative ArithmeticFunction.muStar :=
  ArithmeticFunction.muStar_isMultiplicative

/-- Example 2.1.3. The Möbius function `μ`, lifted to `ℂ`, is multiplicative. -/
public theorem isMultiplicative_moebius :
    ArithmeticFunction.IsMultiplicative (ArithmeticFunction.moebius : ArithmeticFunction ℂ) :=
  ArithmeticFunction.isMultiplicative_moebius.intCast

/-- Example 2.1.3. The divisor function `τ = σ 0`, lifted to `ℂ`, is
multiplicative. -/
public theorem isMultiplicative_divisor :
    ArithmeticFunction.IsMultiplicative
      ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) :=
  ArithmeticFunction.isMultiplicative_sigma.natCast

/-- Euler's totient function `φ = Nat.totient`, viewed as a `ℂ`-valued
arithmetic function. -/
@[expose] public noncomputable def totient : ArithmeticFunction ℂ where
  toFun n := (Nat.totient n : ℂ)
  map_zero' := by simp

/-- Evaluation of `totient`. -/
@[simp] public theorem totient_apply (n : ℕ) : totient n = (Nat.totient n : ℂ) := rfl

/-- Example 2.1.3. Euler's totient function `φ`, lifted to `ℂ`, is multiplicative. -/
public theorem isMultiplicative_totient : ArithmeticFunction.IsMultiplicative totient := by
  refine ⟨by simp, ?_⟩
  intro m n h
  simp only [totient_apply, Nat.totient_mul h, Nat.cast_mul]

end MultiplicativeTuple
