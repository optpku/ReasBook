/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_7_3
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Example 7.4.1: equal polynomial functions, unequal polynomials

Source (Shoup, Example 7.29, §7.2.3 "Polynomial evaluation"). In the ring `ZMod p`, for prime
`p`, Fermat's little theorem gives `x ^ p = x` for all `x ∈ ZMod p`. However, the polynomials
`X ^ p` and `X` in `(ZMod p)[X]` are not the same polynomial; in particular `X ^ p` has degree
`p`, whereas `X` has degree `1`.

Statements only; every proof body is `:= sorry`.
-/

public section

open Polynomial

namespace Ch7

variable (p : ℕ)

/-- Example 7.4.1 (1): for prime `p`, given Fermat's little theorem for `ZMod p` (Theorem 2.7.3,
`ZMod.fermat_pow_card`), the polynomials `X ^ p` and `X` over `ZMod p` define the same polynomial
function on `ZMod p`: for every `x : ZMod p`, the values `x ^ p` and `x` coincide. -/
theorem example_7_4_1_function_agreement [Fact p.Prime]
    (x : ZMod p) :
    (X ^ p).eval x = (X : (ZMod p)[X]).eval x :=
  sorry

/-- Example 7.4.1 (2): for prime `p`, the formal polynomials `X ^ p` and `X` in `(ZMod p)[X]`
are distinct, so polynomials are not identified with the polynomial functions they define. -/
theorem example_7_4_1_polynomials_distinct [Fact p.Prime] :
    (X : (ZMod p)[X]) ^ p ≠ X :=
  sorry

/-- The degree of `X ^ p` over `ZMod p` is `p`; this is the degree contrast underlying the
distinctness of the polynomials `X ^ p` and `X`. -/
theorem natDegree_X_pow_zmod [Fact p.Prime] :
    ((X : (ZMod p)[X]) ^ p).natDegree = p :=
  sorry

end Ch7

/- A canonical check that the relevant API is available. -/
#check @ZMod.fermat_pow_card
#check @Polynomial.natDegree_X_pow
#check @Polynomial.natDegree_X
#check @Polynomial.eval_X
#check @Polynomial.eval_pow

end
