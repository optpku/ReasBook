/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_4

/-!
# Notation 7.4.1: the quotient `(g - g(x)) / (X - x)`

Shoup, §7.2.3 "Polynomial evaluation". By Theorem 7.4.4 (source Theorem 7.12), for a commutative
ring `R`, `g ∈ R[X]` and `x ∈ R`, the polynomial `X - x` divides `g - g(x)`, and the quotient `q`
of the decomposition `g = (X - x) q + g(x)` can be written

`q = (g - g(x)) / (X - x)`.

The quotient is formalized as the public operation `PolyQuotient g x`, computed as the canonical
monic quotient of `g - C (g(x))` by `X - C x`. Its defining multiplicative law, divisibility form,
and uniqueness characterize it independently of the division algorithm. The labeled entry
`notation_7_4_1_quotient` records the textbook identification of the theorem's `q` with it.
-/

public section

universe u

namespace Ch7

/-- Notation 7.4.1. The quotient `(g - g(x)) / (X - x)` in `R[X]`: the canonical monic quotient of
`g - C (g(x))` by `X - C x`. -/
noncomputable def PolyQuotient {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    Polynomial R :=
  (g - Polynomial.C (Polynomial.eval x g)) /ₘ (Polynomial.X - Polynomial.C x)

/-- Notation 7.4.1. Defining property of `PolyQuotient g x`: multiplying it by `X - x` returns
`g - g(x)`. -/
theorem polyQuotient_mul_sub {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    (Polynomial.X - Polynomial.C x) * PolyQuotient g x =
      g - Polynomial.C (Polynomial.eval x g) :=
  sorry

/-- Notation 7.4.1. The source's divisibility statement: `X - x` divides `g - g(x)`, with
`PolyQuotient g x` as an explicit cofactor. -/
theorem polyQuotient_dvd_sub {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    (Polynomial.X - Polynomial.C x) ∣ g - Polynomial.C (Polynomial.eval x g) :=
  sorry

/-- Notation 7.4.1. The decomposition of Theorem 7.4.4 with the explicit quotient
`q := PolyQuotient g x`. -/
theorem polyQuotient_spec {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    g = (Polynomial.X - Polynomial.C x) * PolyQuotient g x +
        Polynomial.C (Polynomial.eval x g) :=
  sorry

/-- Notation 7.4.1. Uniqueness of the quotient: any `q` satisfying the decomposition
`g = (X - x) q + g(x)` equals `PolyQuotient g x`. -/
theorem polyQuotient_unique {R : Type u} [CommRing R] (g : Polynomial R) (x : R)
    (q : Polynomial R)
    (hq : g = (Polynomial.X - Polynomial.C x) * q + Polynomial.C (Polynomial.eval x g)) :
    q = PolyQuotient g x :=
  sorry

/-- Notation 7.4.1. The textbook statement: the polynomial `q` of the Theorem 7.4.4 decomposition
may be written as the quotient `(g - g(x)) / (X - x)`, here the operation `PolyQuotient g x`. -/
theorem notation_7_4_1_quotient {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    g = (Polynomial.X - Polynomial.C x) * PolyQuotient g x +
        Polynomial.C (Polynomial.eval x g) :=
  sorry

end Ch7

end
