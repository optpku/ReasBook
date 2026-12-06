/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2_Dirichlet
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_3_SpecialFunctions
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# Proposition 2.11.1 (Shoup, §2.9 "Summations over divisors")

For every arithmetic function `f` on the positive integers, `I ⋆ f = f`, and
`(1 ⋆ f)(n) = ∑_{d ∣ n} f d` for every positive `n`; hence `I` is a multiplicative identity for
the Dirichlet product, while `1 ⋆ ·` is the summation-over-divisors operator.

The concrete data `I` (`identity`) and `1` (`constOne`) and the Dirichlet product
`dirichletProduct` are owned by Definitions 2.11.2 and 2.11.3. Mathlib's canonical zero-extended
version of the second formula is `ArithmeticFunction.coe_zeta_mul_apply`, recorded below as a
labeled `#check` with `ζ` in place of `1`.

Statements only; every proof body is `:= sorry`.
-/

public section

open Finset

namespace Shoup

namespace ArithmeticFunction

/-- Proposition 2.11.1 (1): the identity arithmetic function `I` is a left identity
for the Dirichlet product, `I ⋆ f = f`. -/
theorem dirichletProduct_identity_left {R : Type u} [Semiring R]
    (f : Shoup.ArithmeticFunction R) :
    dirichletProduct (identity : Shoup.ArithmeticFunction R) f = f :=
  sorry

/-- Proposition 2.11.1 (2): at every positive index `n`, the Dirichlet product `1 ⋆ f` of
the constant function `1` with `f` is the sum `∑ d ∈ n.divisors, f d` over the positive
divisors `d` of `n`, the index `d` being read as the positive integer `⟨d, 0 < d⟩`. -/
theorem dirichletProduct_constOne_apply {R : Type u} [Semiring R]
    (f : Shoup.ArithmeticFunction R) (n : ℕ) (hn : 0 < n) :
    dirichletProduct (constOne : Shoup.ArithmeticFunction R) f ⟨n, hn⟩ =
      ∑ e ∈ n.divisors.attach, f ⟨e.1, Nat.pos_of_mem_divisors e.2⟩ :=
  sorry

/-! Proposition 2.11.1, canonical form: mathlib's `ArithmeticFunction.coe_zeta_mul_apply` states
the summation-over-divisors formula in the zero-extended owner, with `ζ` playing the role of `1`. -/

#check @ArithmeticFunction.coe_zeta_mul_apply

end ArithmeticFunction

end Shoup

end
