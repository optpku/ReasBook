/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Assumption_7_4_2_UnitLagrange

/-!
# Assumption 7.4.2: Lagrange interpolation with unit node differences

Shoup, §7.5, after Lagrange interpolation (project Theorem 7.4.7). The field hypothesis is
weakened: the coefficient ring is only a commutative ring `R`, provided that `x i - x j` is a unit
for all distinct selected nodes. Unit differences make each normalising product
`∏ j ∈ s.erase i, (x i - x j)` a unit, so the classical Lagrange sum is the explicit polynomial
`Ch7.unitLagrangePolynomial` in `R[X]`, and it takes the value `y i` at each node `x i`.

The degree and uniqueness clauses of Theorem 7.4.7 are *not* consequences of this weakening over
a general commutative ring; they are owned by the field item `Ch7.Theorem_7_4_7`.
-/

public section

universe u v

open Polynomial Finset

namespace Ch7

variable {R : Type u} [CommRing R]

/-- Assumption 7.4.2. Weakening the field hypothesis of Lagrange interpolation (project Theorem
7.4.7): for a commutative ring `R` in which `x i - x j` is a unit for all distinct selected nodes
`i, j ∈ s`, there are unit normalisers `u : ι → Rˣ` with
`Units.val (u i) = ∏ j ∈ s.erase i, (x i - x j)`, and the normalised Lagrange sum
`unitLagrangePolynomial s x y u = ∑ i ∈ s, C (y i * Units.val ((u i)⁻¹)) * eraseNodal s x i`
is an explicit polynomial of `R[X]` taking the prescribed values `y i` at the nodes `x i`.
Thus only the commutative-ring hypothesis and unit node differences are needed. -/
theorem assumption_7_4_2 {ι : Type v} [DecidableEq ι] (s : Finset ι) (x y : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) :
    ∃ u : ι → Rˣ,
      (∀ i ∈ s, Units.val (u i) = ∏ j ∈ s.erase i, (x i - x j)) ∧
        ∀ i ∈ s, (unitLagrangePolynomial s x y u).eval (x i) = y i := sorry

theorem assumption_7_4_2_unique_interpolation {ι : Type v} [DecidableEq ι] [Nontrivial R]
    (s : Finset ι) (x y : ι → R)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) :
    ∃! g : Polynomial R, g.degree < (s.card : WithBot ℕ) ∧
      ∀ i ∈ s, g.eval (x i) = y i := by
  sorry

end Ch7

end
