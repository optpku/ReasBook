/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_1_Arithmetic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2_Dirichlet
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_3_SpecialFunctions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_11_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_11_2
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# The Möbius function and its Dirichlet-product inverse (Shoup, Remark 2.11.3)

Remark 2.11.3 is the transition between Theorem 2.38 (pipeline item Theorem 2.11.2) and the
Möbius inversion formula. Setting `f := 1` in Theorem 2.38 gives `∑_{d ∣ n} μ(d) = 1` if
`n = 1` and `0` if `n > 1`; equivalently `1 ⋆ μ = I`, so the constant function `1` and the
Möbius function `μ` are inverse to each other with respect to the Dirichlet product.

Mathlib's canonical owner `ArithmeticFunction` supplies the carrier, with `ζ` the zero
extension of the constant function `1`, `μ` the Möbius function, and `1` the identity
arithmetic function `I`. The Dirichlet-product identity `ζ * μ = 1` and the invertibility of
`ζ` (with inverse `μ`) are already mathlib instances, so they are recorded here as canonical
`#check` entries rather than redeclared.

Statements only; every proof body is `:= sorry`.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Remark 2.11.3 (1): setting `f := 1` in Theorem 2.38 gives, for every nonzero `n`,
`∑_{d ∣ n} μ(d) = 1` if `n = 1` and `0` if `n > 1`, i.e. `∑_{d ∣ n} μ(d) = I(n)`. -/
theorem moebius_divisorSum_eq_ite {R : Type u} [Ring R] {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : R) = if n = 1 then (1 : R) else 0 :=
  sorry

/-!
Remark 2.11.3: canonical owners in mathlib, where mathlib's `1` is the identity arithmetic
function `I` and `ζ` is the zero extension of the source constant function `1`. The identity
`1 ⋆ μ = I`, the mutual-inverse property, and its source-carrier form are already provided by
`coe_zeta_mul_coe_moebius`, `coe_moebius_mul_coe_zeta`, `zetaUnit`, `inv_zetaUnit`, and
`Shoup.ArithmeticFunction.toZeroHom_dirichletProduct_constOne_mu` from Proposition 2.11.2.
-/
#check @ArithmeticFunction.coe_zeta_mul_coe_moebius
#check @ArithmeticFunction.coe_moebius_mul_coe_zeta
#check @ArithmeticFunction.coe_zeta_mul_apply
#check @ArithmeticFunction.zetaUnit
#check @ArithmeticFunction.inv_zetaUnit
#check @Shoup.ArithmeticFunction.toZeroHom_dirichletProduct_constOne_mu
#check @IsMultiplicative.mobius_mul_sum_divisors_eq_prod_primeFactors

end
