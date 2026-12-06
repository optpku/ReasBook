/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2_Dirichlet
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_3_SpecialFunctions
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Proposition 2.11.2 (Shoup, §2.9 "Summations over divisors")

Setting `f = 1` in Theorem 2.11.2 (the product formula
`∑ d ∈ n.divisors, μ d * f d = ∏ p ∈ n.primeFactors, (1 - f p)`) yields

  `∑_{d ∣ n} μ d = 1` if `n = 1`, and `= 0` if `n > 1`;

in the language of Dirichlet products this is `1 ⋆ μ = I`. Hence, with respect to the Dirichlet
product, the constant function `1` and the Möbius function `μ` are multiplicative inverses of
one another.

Translation: the source carrier is `Shoup.ArithmeticFunction R` with the Dirichlet product
`dirichletProduct` of Definitions 2.11.2 and 2.11.3; `μ` is the concrete integer-valued
`ArithmeticFunction.moebius` read in the value ring `R`, and mathlib's canonical form of
`1 ⋆ μ = I` is `ArithmeticFunction.coe_zeta_mul_coe_moebius` (`ζ * μ = 1`) in the commutative
ring of arithmetic functions, whose unit `ζ * μ = 1` reads `1 ⋆ μ = I`.

The concrete Möbius function and its zero-extension bridge are proved below.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius

namespace Shoup

namespace ArithmeticFunction

/-- The Möbius function as a concrete source arithmetic function with values in `R`: the positive
index `⟨n, _⟩` is sent to the integer value `μ n` read in `R`. -/
noncomputable def muFun (R : Type u) [CommRing R] [Algebra ℤ R] :
    Shoup.ArithmeticFunction R :=
  fun n ↦ algebraMap ℤ R (μ n.1)

/-- Value formula for `muFun`: at every positive index `n` the Möbius function takes the value
`algebraMap ℤ R (μ n)` in `R`. -/
theorem muFun_apply {R : Type u} [CommRing R] [Algebra ℤ R] (n : ℕ) (hn : 0 < n) :
    muFun R ⟨n, hn⟩ = algebraMap ℤ R (μ n) := by
  unfold muFun
  rfl

/-- Zero-extension bridge: `toZeroHom` of `muFun R` is mathlib's canonical Möbius function with
values in `R`. -/
theorem toZeroHom_muFun {R : Type u} [CommRing R] [Algebra ℤ R] :
    toZeroHom (muFun R) = ((μ : _root_.ArithmeticFunction R) : _root_.ArithmeticFunction R) := by
  apply _root_.ArithmeticFunction.ext
  intro n
  by_cases hn : 0 < n
  · simp only [toZeroHom_apply, dif_pos hn, muFun_apply, _root_.ArithmeticFunction.intCoe_apply]
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ R) (μ n)
  · simp [Nat.eq_zero_of_not_pos hn]

/-- Proposition 2.11.2 (3): in the language of Dirichlet products on the source carrier, the
Dirichlet product of the constant function `1` and the Möbius function `μ` is the identity
function `I`, i.e. `1 ⋆ μ = I`. -/
theorem dirichletProduct_constOne_mu_eq_identity {R : Type u} [CommRing R] [Algebra ℤ R] :
    dirichletProduct (constOne : Shoup.ArithmeticFunction R) (muFun R) =
      (identity : Shoup.ArithmeticFunction R) :=
  sorry

/-- Proposition 2.11.2 (4): bridge form of `1 ⋆ μ = I`, expressing the zero-extension of the
Dirichlet product `1 ⋆ μ` as mathlib's canonical unit arithmetic function `1`; equivalently, the
constant function `1` and the Möbius function `μ` are multiplicative inverses for the Dirichlet
product. -/
theorem toZeroHom_dirichletProduct_constOne_mu {R : Type u} [CommRing R] [Algebra ℤ R] :
    toZeroHom (dirichletProduct (constOne : Shoup.ArithmeticFunction R) (muFun R)) =
      (1 : _root_.ArithmeticFunction R) :=
  sorry

/-- Proposition 2.11.2 (1): the first branch of the displayed case distinction. For a positive
integer `n` with `n = 1`, the Möbius divisor sum `∑_{d ∣ n} μ d` equals `1`; the summand index
`d` is read as the positive integer `⟨d, 0 < d⟩`. -/
theorem sum_mu_divisors_eq_one_of_eq_one {R : Type u} [CommRing R] [Algebra ℤ R] (n : ℕ)
    (hn : 0 < n) (h : n = 1) :
    ∑ e ∈ n.divisors.attach, muFun R ⟨e.1, Nat.pos_of_mem_divisors e.2⟩ = 1 :=
  sorry

/-- Proposition 2.11.2 (2): the second branch of the displayed case distinction. For a positive
integer `n` with `n > 1` (written `n ≠ 1` on a positive index), the Möbius divisor sum
`∑_{d ∣ n} μ d` equals `0`. -/
theorem sum_mu_divisors_eq_zero_of_ne_one {R : Type u} [CommRing R] [Algebra ℤ R] (n : ℕ)
    (hn : 0 < n) (h : n ≠ 1) :
    ∑ e ∈ n.divisors.attach, muFun R ⟨e.1, Nat.pos_of_mem_divisors e.2⟩ = 0 :=
  sorry

end ArithmeticFunction

end Shoup

/-! Proposition 2.11.2, canonical form: mathlib owns the Dirichlet-product identity as
`ArithmeticFunction.coe_zeta_mul_coe_moebius` (`ζ * μ = 1`, the source's `1 ⋆ μ = I`) and
`ArithmeticFunction.coe_moebius_mul_coe_zeta` (`μ * ζ = 1`, the commuted form). -/

#check @ArithmeticFunction.coe_zeta_mul_coe_moebius
#check @ArithmeticFunction.coe_moebius_mul_coe_zeta

end
