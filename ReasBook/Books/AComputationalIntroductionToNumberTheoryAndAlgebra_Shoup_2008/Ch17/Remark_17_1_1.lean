/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

open Polynomial

/-!
# Remark 17.1.1 (source §17.1 "Basic arithmetic"): coefficientwise addition and subtraction

Shoup, §17.1, under the section's standing representation of `g = ∑_{i=0}^{k-1} aᵢ Xⁱ ∈ R[X]` by its
coefficient vector `(a₀, a₁, …, a_{k-1})`, observes:

> For addition and subtraction, all we need to do is to add or subtract coefficient vectors.

That is, `g + h` and `g − h` are computed coefficient by coefficient on that vector. This file is a
check-only bridge: the mathematical owner of the fact is mathlib's canonical, unconditional
`@[simp]` pair `Polynomial.coeff_add` and `Polynomial.coeff_sub`, and the labeled checks below state
them in the source's coefficient-vector form, indexed by the coefficient position `i`. No
declaration is introduced here. The remark makes no complexity claim — the `O(len(g) + len(h))`
cost is a separate source item (Theorem 17.1(i)) — so no running-time clause is attached at this
label.
-/

public section

universe u

/- Remark 17.1.1: for addition and subtraction, all we need to do is to add or subtract
coefficient vectors. Coefficientwise addition and subtraction of the coefficient vector, i.e.
`(g + h).coeff i = g.coeff i + h.coeff i` over any `Semiring` and
`(g - h).coeff i = g.coeff i - h.coeff i` over any `Ring`. -/
#check (@Polynomial.coeff_add : ∀ {R : Type u} [Semiring R] (g h : R[X]) (i : ℕ),
  (g + h).coeff i = g.coeff i + h.coeff i)
#check (@Polynomial.coeff_sub : ∀ {R : Type u} [Ring R] (g h : R[X]) (i : ℕ),
  (g - h).coeff i = g.coeff i - h.coeff i)

end
