/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Example 7.6.6: coefficientwise extension of a ring homomorphism to polynomials

Shoup, Example 7.46 (item label `Example 7.6.6`): a ring homomorphism `ρ : R → R'` extends to a
ring homomorphism `ρ̄ : R[X] → R'[X]` by `ρ̄(∑ᵢ aᵢXⁱ) = ∑ᵢ ρ(aᵢ)Xⁱ`.

In mathlib the canonical owner is the bundled homomorphism
`Polynomial.mapRingHom ρ : R[X] →+* R'[X]`, whose underlying function is the coefficientwise
image `Polynomial.map ρ`, as recorded by `Polynomial.coe_mapRingHom`. The source's compact
notation is `ā = ρ a` and `ḡ = Polynomial.mapRingHom ρ g`. The declarations below are the
source's defining formula, the coefficient read-off, and the two displayed verification
identities (`ρ(g + h) = ρ(g) + ρ(h)` and `ρ(gh) = ρ(g)ρ(h)`). The elimination-index sums
`sᵢ = aᵢ + bᵢ` and
`pᵢ = ∑_{i = j + k} aⱼbₖ` are the `coeff_add` and `coeff_mul` expansions, recovered through the
coefficient formula; no separate definition is needed. The source works over commutative rings,
while the coefficientwise construction only uses semiring structure.
-/

@[expose] public section

open Polynomial

namespace Ch7

universe u v

/-- Example 7.6.6: a ring homomorphism `f : R →+* S` extends coefficientwise to polynomials,
`(Polynomial.mapRingHom f) g = ∑ i ∈ g.support, C (f (g.coeff i)) * X ^ i`. -/
theorem example_7_6_6_mapRingHom_eq_sum {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (g : Polynomial R) :
    Polynomial.mapRingHom f g = ∑ i ∈ g.support, C (f (g.coeff i)) * X ^ i := sorry

/-- Example 7.6.6: the coefficient of `X ^ n` in the image `ρ̄ g` is the image `ρ (g.coeff n)`
of the coefficient of `g`. -/
theorem example_7_6_6_mapRingHom_coeff {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (g : Polynomial R) (n : ℕ) :
    (Polynomial.mapRingHom f g).coeff n = f (g.coeff n) := sorry

/-- Example 7.6.6: the coefficientwise extension is additive,
`ρ̄ (g + h) = ρ̄ g + ρ̄ h`. -/
theorem example_7_6_6_map_add {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (g h : Polynomial R) :
    Polynomial.mapRingHom f (g + h) =
      Polynomial.mapRingHom f g + Polynomial.mapRingHom f h := sorry

/-- Example 7.6.6: the coefficientwise extension is multiplicative,
`ρ̄ (g * h) = ρ̄ g * ρ̄ h`. -/
theorem example_7_6_6_map_mul {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (g h : Polynomial R) :
    Polynomial.mapRingHom f (g * h) =
      Polynomial.mapRingHom f g * Polynomial.mapRingHom f h := sorry

end Ch7

/-! Canonical anchors for the source's extension homomorphism and its underlying function. -/
#check @Polynomial.mapRingHom
#check @Polynomial.coe_mapRingHom
#check @Polynomial.coeff_map
