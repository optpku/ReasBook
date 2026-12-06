/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_7_1_Multiplicity

open Polynomial

public section

/-- Proposition 16.7.1: `ν_p (g * h) = ν_p g + ν_p h` for all polynomials `g, h` and all `p`
(equation 16.1), including `g = 0` or `h = 0`. -/
theorem nu_mul_additive {F : Type u} [Field F] (p g h : Polynomial F) :
    nu p (g * h) = nu p g + nu p h := sorry

end
