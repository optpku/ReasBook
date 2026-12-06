/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_2_2
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Irreducible polynomials of degree 30 over `ZMod 2`

The source asks how many irreducible polynomials of degree `30` there are over
`ZMod 2`. The source's `Π_F(ℓ)` counts *monic* irreducible polynomials (Definition
19.2.2, formalized as `Polynomial.numberOfMonicIrreducibles`). Over `ZMod 2` every nonzero
element is `1`, so every irreducible polynomial is monic and the non-monic phrasing
denotes the same count; the bridge `numberOfIrreducibles_eq_monicCount_30_zmod2`
records this.

The general identity `ℓ · Π_F(ℓ) = ∑_{k ∣ ℓ} μ(k) q^{ℓ/k}` is the subject of
Exercise 19.1 (`q = #F`), not of this exercise; it is only cross-referenced here.
Specializing it to `ℓ = 30` and `q = 2` gives `Π = (1/30)·(2^30 − 2^15 − 2^10 − 2^6 +
2^5 + 2^3 + 2^2 − 2)`. Since `30 = 2 · 3 · 5`, the divisors with nonzero Möbius value
are `1, 2, 3, 5, 6, 10, 15, 30` with `μ(k) = 1` for `k ∈ {1, 6, 10, 15}`, and the sum is
`1073708010`; hence `Π = 1073708010 / 30 = 35790267`.
-/

public section

open Polynomial

namespace Ch19

/-- Exercise 19.2.3: there are `35790267` irreducible polynomials of degree `30` over
`ZMod 2`. This is the Möbius identity of Exercise 19.1 specialized to `q = 2`, `ℓ = 30`:
the Möbius sum is `2^30 − 2^15 − 2^10 − 2^6 + 2^5 + 2^3 + 2^2 − 2 = 1073708010`, so
`Π = 1073708010 / 30 = 35790267`; the same value counts all irreducible polynomials of
degree `30` since `ZMod 2` has trivial unit group. -/
theorem numberOfIrreducibles_eq_30_zmod2 :
    Nat.card {f : (ZMod 2)[X] // Irreducible f ∧ f.natDegree = 30} = 35790267 := sorry

/-- The source's `Π_F(ℓ)` (Definition 19.2.2) is genuine data: over `ZMod 2` in degree
`30` the monic irreducible count is the numeral `35790267`. -/
theorem numberOfMonicIrreducibles_30_zmod2 :
    numberOfMonicIrreducibles (ZMod 2) 30 = 35790267 := sorry

/-- Over `ZMod 2` the number of all irreducible polynomials of degree `30` equals the
number of monic irreducible polynomials of degree `30`, because the unit group of
`ZMod 2` is trivial. -/
theorem numberOfIrreducibles_eq_monicCount_30_zmod2 :
    Nat.card {f : (ZMod 2)[X] // Irreducible f ∧ f.natDegree = 30} =
      numberOfMonicIrreducibles (ZMod 2) 30 := sorry

/-- The concrete Möbius sum for `q = 2` and `ℓ = 30` in `ℚ`, evaluating to the answer
`35790267` of Exercise 19.2.3. -/
theorem sum_moebius_card_pow_30_zmod2 :
    (∑ k ∈ (30 : ℕ).divisors,
        (ArithmeticFunction.moebius k : ℚ) * (2 : ℚ) ^ (30 / k)) / 30 = 35790267 := sorry

/-
Canonical vocabulary behind this item: the existing monic count owner and its
finiteness instances.
-/
#check @Polynomial.numberOfMonicIrreducibles
#check @Polynomial.numberOfMonicIrreducibles_eq_fintype_card
#check @Polynomial.fintypeIrreducibleMonicDegreeEq

end Ch19

end
