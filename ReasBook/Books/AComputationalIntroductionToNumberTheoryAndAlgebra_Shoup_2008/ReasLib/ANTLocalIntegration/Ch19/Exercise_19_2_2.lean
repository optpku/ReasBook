/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.IrreducibleCount
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Exercise 19.2.2: Möbius inversion for the irreducible polynomial count

Starting from Theorem 19.2.7 (`q ^ l = ∑ k ∣ l, k · Π_F(k)`), Möbius inversion yields the
explicit formula `Π_F(l) = l⁻¹ ∑_{k ∣ l} μ(k) q^(l/k)`, where `q = Fintype.card F` and
`Π_F(k)` is `Polynomial.numberOfMonicIrreducibles F k`. The source image labels
Theorem 19.2.7 as Theorem 19.11.
-/

@[expose] public section

universe u

open Polynomial
open scoped ArithmeticFunction.Moebius

namespace Ch19

namespace Exercise_19_2_2

/-- The field cardinality power `q ^ l`, with `q = Fintype.card F`, valued in `ℤ` so that
the Möbius sum does not truncate its negative terms. -/
def cardPow (F : Type u) [Fintype F] (l : ℕ) : ℤ := (Fintype.card F : ℤ) ^ l

/-- `cardPow F l` is the cardinality of `F` raised to the `l`-th power. -/
theorem cardPow_def (F : Type u) [Fintype F] (l : ℕ) :
    cardPow F l = (Fintype.card F : ℤ) ^ l := sorry

/-- Exercise 19.2.2: the Möbius inversion of Theorem 19.2.7 (labelled Theorem 19.11 in the
source) in its integral Dirichlet-convolution form: for a finite field `F` of cardinality
`q` and `l ≥ 1`,
`∑_{a * b = l} μ(a) · q ^ b = l · Π_F(l)`, where `Π_F(l)` is the number of monic
irreducible polynomials of degree `l` over `F`. -/
theorem moebiusInversionFormula (F : Type u) [Field F] [Fintype F] (l : ℕ) (hl : 0 < l) :
    ∑ x ∈ l.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * cardPow F x.2 =
      (l : ℤ) * Polynomial.numberOfMonicIrreducibles F l := sorry

/-- The source's divisor-sum form of Exercise 19.2.2:
`∑_{k ∣ l} μ(k) q^(l/k) = l · Π_F(l)` as natural numbers. -/
theorem moebiusSum_eq_mul_numberOfMonicIrreducibles (F : Type u) [Field F] [Fintype F]
    (l : ℕ) (hl : 0 < l) :
    ∑ k ∈ l.divisors, (ArithmeticFunction.moebius k : ℤ) *
        (Fintype.card F : ℤ) ^ (l / k) =
      (l : ℤ) * (Polynomial.numberOfMonicIrreducibles F l : ℤ) := sorry

/-- Möbius values are signed; division takes place after summation. -/
theorem numberOfMonicIrreducibles_eq_moebiusSum_div (F : Type u) [Field F] [Fintype F]
    (l : ℕ) (hl : 0 < l) :
    (Polynomial.numberOfMonicIrreducibles F l : ℚ) =
      (∑ k ∈ l.divisors, (ArithmeticFunction.moebius k : ℚ) *
        (Fintype.card F : ℚ) ^ (l / k)) / (l : ℚ) := sorry

end Exercise_19_2_2
end Ch19
end
