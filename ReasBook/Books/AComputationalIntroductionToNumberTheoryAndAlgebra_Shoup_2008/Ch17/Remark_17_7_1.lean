/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Remark 17.7.1 (announcement of polynomial interpolation with errors)

Source (Shoup, §17.5.2, opening remark):

> We now discuss the polynomial analog of the application in §4.6.2.

This is a transitional announcement: it introduces no definition, proposition, equation, algorithm,
or cost bound of its own. The mathematics it announces — the polynomial interpolation-with-errors
application, including the encoding `g ↦ (g(x_i))_{i ∈ Fin k}` of polynomials of degree `< k` and
their recovery by interpolation — is owned by the following item, `Ch17.Remark_17_7_2`. The
cross-reference to §4.6.2 asserts no relation that can be formalized at this label, so it is not
encoded as a theorem.

This item therefore has no formal owner and no new declaration or instance: the single labeled entry
below is a canonical `#check` block recording the interpolation vocabulary of the announced
subsection.
-/

/- Remark 17.7.1 — the polynomial interpolation vocabulary of the announced subsection.
The remark asserts nothing, so there is no proposition to state and no owner to introduce;
the names below are the existing canonical owners of the objects in the announced encoding
and interpolation. -/

-- Polynomials of degree `< k`, the encoding domain under discussion in §17.5.2.
#check @Polynomial.degreeLT
-- Evaluation `g ↦ g(x)` at a point, the component map of the announced encoding.
#check @Polynomial.eval
-- Lagrange interpolation, the recovery of a polynomial from its values at distinct nodes.
#check @Lagrange.interpolate
