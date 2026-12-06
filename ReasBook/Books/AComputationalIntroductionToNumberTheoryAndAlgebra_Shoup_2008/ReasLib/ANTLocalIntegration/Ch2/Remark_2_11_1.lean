/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2_Dirichlet
public import Mathlib.NumberTheory.Divisors

/-!
# Commutativity and associativity of the Dirichlet product (Shoup, Remark 2.11.1)

For arithmetic functions `f g h : Shoup.ArithmeticFunction R` over a commutative semiring `R`, the
Dirichlet product `dirichletProduct` of Definition 2.11.2 is commutative and associative. The
source displays the associativity computation at a positive index `n` as the common triple sum

  `(f ⋆ (g ⋆ h))(n) = ∑_{d₁ d₂ d₃ = n} f d₁ * g d₂ * h d₃ = ((f ⋆ g) ⋆ h)(n)`,

the sum being over all triples `(d₁, d₂, d₃)` of positive integers with `d₁ * d₂ * d₃ = n`.
The canonical mathlib layer `ArithmeticFunction R` owns only the zero-extended analogue of these
laws (`mul_comm`, `mul_assoc` from `CommSemiring`), so the source carrier keeps its own statements
here.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace Shoup

namespace ArithmeticFunction

/-- Remark 2.11.1 (1): the Dirichlet product is commutative,
`f ⋆ g = g ⋆ f`, for arithmetic functions with values in a commutative semiring. -/
theorem dirichletProduct_comm {R : Type u} [CommSemiring R]
    (f g : Shoup.ArithmeticFunction R) :
    dirichletProduct f g = dirichletProduct g f :=
  sorry

/-- Remark 2.11.1 (2): the Dirichlet product is associative,
`f ⋆ (g ⋆ h) = (f ⋆ g) ⋆ h`, for arithmetic functions with values in a commutative semiring. -/
theorem dirichletProduct_assoc {R : Type u} [CommSemiring R]
    (f g h : Shoup.ArithmeticFunction R) :
    dirichletProduct f (dirichletProduct g h) =
      dirichletProduct (dirichletProduct f g) h :=
  sorry

/-- Remark 2.11.1 (3): the source's displayed equality at a positive index `n`, namely
`(f ⋆ (g ⋆ h))(n) = ((f ⋆ g) ⋆ h)(n)`, where both sides are the triple sum
`∑_{d₁ d₂ d₃ = n} f d₁ * g d₂ * h d₃` over all triples of positive integers with product `n`. -/
theorem dirichletProduct_assoc_apply {R : Type u} [CommSemiring R]
    (f g h : Shoup.ArithmeticFunction R) (n : ℕ) (hn : 0 < n) :
    dirichletProduct f (dirichletProduct g h) ⟨n, hn⟩ =
      dirichletProduct (dirichletProduct f g) h ⟨n, hn⟩ :=
  sorry

/-- Bridge to the canonical layer: zero-extending the Dirichlet product is insensitive to the order
of the factors, `toZeroHom (f ⋆ g) = toZeroHom (g ⋆ f)`. -/
theorem toZeroHom_dirichletProduct_comm {R : Type u} [CommSemiring R]
    (f g : Shoup.ArithmeticFunction R) :
    toZeroHom (dirichletProduct f g) = toZeroHom (dirichletProduct g f) :=
  sorry

/-- Bridge to the canonical layer: zero-extension transports the associativity law,
`toZeroHom (f ⋆ (g ⋆ h)) = toZeroHom ((f ⋆ g) ⋆ h)`. -/
theorem toZeroHom_dirichletProduct_assoc {R : Type u} [CommSemiring R]
    (f g h : Shoup.ArithmeticFunction R) :
    toZeroHom (dirichletProduct f (dirichletProduct g h)) =
      toZeroHom (dirichletProduct (dirichletProduct f g) h) :=
  sorry

/-- The literal triple-divisor sum between the two associative bracketings. -/
theorem dirichletProduct_assoc_apply_triples {R : Type u} [CommSemiring R]
    (f g h : Shoup.ArithmeticFunction R) (n : ℕ) (hn : 0 < n) :
    dirichletProduct f (dirichletProduct g h) ⟨n, hn⟩ =
      ∑ ab ∈ n.divisorsAntidiagonal, ∑ cd ∈ ab.2.divisorsAntidiagonal,
        (toZeroHom f) ab.1 * (toZeroHom g) cd.1 * (toZeroHom h) cd.2 :=
  sorry

end ArithmeticFunction

end Shoup

end
