/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Exercise 20.2.3: computing `φ` from the formula (20.1)

Formula (20.1) of §20.2 (Shoup, *A Computational Introduction to Number Theory and Algebra*),
valid in the finite-field setting: for `α` in an algebraic extension `E` of a finite field `F`
of order `q`, with `k := deg_F(α) = NatDegree(minpoly F α)`, the minimal polynomial `φ` of
`α` over `F` is the product of `Y - α ^ (q ^ i)` over `0 ≤ i < k`.
-/

open Polynomial

public section

namespace MinimalPolynomialQuotient

/-- Exercise 20.2.3: formula (20.1), `φ(Y) = ∏_{i = 0}^{k - 1} (Y - α ^ (q ^ i))`, where
`φ := minpoly F α`, `k := (minpoly F α).natDegree` is the degree of `α` over `F`, `q :=
Fintype.card F` is the order of the finite field `F`, `σ :=
FiniteField.frobeniusAlgEquivOfAlgebraic F E` is the `q`-th power map, and the conjugates of
`α` are `σ ^ [i] α = α ^ (q ^ i)`. Since the factors `Y - σ ^ [i] α` lie in `E[X]` rather than
`F[X]`, the identity is stated in `E[X]`: the polynomial `φ` with coefficients mapped into `E`
equals the product of `(X - C (σ ^ [i] α))` over `i ∈ Finset.range k`. -/
theorem minpoly_eq_prod_conjugates {F E : Type u} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) :
    (minpoly F α).map (algebraMap F E)
      = ∏ i ∈ Finset.range (minpoly F α).natDegree,
        ((X : E[X]) - C ((FiniteField.frobeniusAlgEquivOfAlgebraic F E)^[i] α)) :=
  sorry

/-- Exercise 20.2.3: the conjugate `σ ^ [i] α` in formula (20.1) is the `q ^ i`-th power of `α`,
where `q := Fintype.card F` and `σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E`; this is the
value-level identification used when evaluating the product. -/
theorem frobenius_iterate_apply {F E : Type u} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) (i : ℕ) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic F E)^[i] α
      = α ^ (Fintype.card F ^ i) :=
  sorry

end MinimalPolynomialQuotient

end
