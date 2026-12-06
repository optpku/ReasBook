/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.Evaluation

/-!
# Definition 7.4.1: polynomials, polynomial functions, and polynomial evaluation

Shoup, §7.2.3 "Polynomial evaluation" (source line ~10800):

Polynomial evaluation gives a function on the coefficient ring. Equality of formal polynomials is determined by their coefficients. See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 197.










The evaluation map `g ↦ (x ↦ g(x))` is mathlib's canonical owner `Polynomial.eval`, whose defining
power-sum formula `g(x) = Σᵢ aᵢ xⁱ` is mathlib's `Polynomial.eval_eq_sum`. The item's structural
contrasts are owned here by `Polynomial.coeff_eq_iff_eq` (formal side: polynomials are equal iff
their coefficients are equal) and `Polynomial.eval_eq_iff_eq` (functional side: two polynomial
functions are equal iff their values agree at all points of `R`, under the source-side conditions
`[IsDomain R] [Infinite R]` required by `Polynomial.funext`); both live in
`ReasLib.Algebra.Polynomial.Evaluation`.

The source's closing remark that "the ring of polynomial functions on `R` ... in general has a
different structure from the ring of polynomials over `R`" is recorded as a caveat only: the source
supplies no defining data or evaluation map `R[X] → (R → R)` for that ring, so it is *not* turned
into a structure or bundled owner.
-/

public section

universe u

/- Definition 7.4.1. A polynomial `g = Σᵢ aᵢ Xⁱ ∈ R[X]` defines the polynomial function on `R`
sending `x ∈ R` to `Σᵢ aᵢ xⁱ ∈ R`, written `g(x)`; polynomials are formal expressions, equal iff
their coefficients agree, while the induced functions are equal iff their values agree at all points
of `R`. The power-sum law for `g(x)` is the canonical mathlib owner `Polynomial.eval_eq_sum`; the
formal-side owner `Polynomial.coeff_eq_iff_eq` and the functional-side owner
`Polynomial.eval_eq_iff_eq` are checked below together with the canonical mathlib owners
`Polynomial.eval`, `Polynomial.coeff_inj`, and `Polynomial.funext`. -/
#check (@Polynomial.eval_eq_sum : ∀ {R : Type u} [Semiring R] (g : Polynomial R) (x : R),
    g.eval x = g.sum (fun e a ↦ a * x ^ e))
#check (Polynomial.coeff_eq_iff_eq : ∀ {R : Type u} [Semiring R] (g h : Polynomial R),
    g.coeff = h.coeff ↔ g = h)
#check (Polynomial.eval_eq_iff_eq : ∀ {R : Type u} [CommRing R] [IsDomain R] [Infinite R]
    (g h : Polynomial R), (∀ x : R, g.eval x = h.eval x) ↔ g = h)
#check @Polynomial.eval
#check @Polynomial.coeff_inj
#check @Polynomial.funext

end
