/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Divisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_2

/-!
Exercise 2.11.3: multiplicativity of the Dirichlet product

Exercise 2.11.3 (source Exercise 2.48, Shoup §2.9 "Summations over divisors"): if `f` and `g`
are multiplicative arithmetic functions, then so is their Dirichlet product `f ⋆ g`
(hint: use Exercise 1.18).

In Lean, "multiplicative" is `ArithmeticFunction.IsMultiplicative` (Definition 2.11.5: `f 1 = 1`
and `f (n * m) = f n * f m` for coprime `n`, `m`), and `⋆` is multiplication on
`ArithmeticFunction R`, i.e. Dirichlet convolution. Values are generalized from `ℝ` to an
arbitrary commutative semiring `R`; `R = ℝ` is an instance. The divisor-sum presentation of
Definition 2.11.2 is recovered through
`ArithmeticFunction.dirichletProduct_apply_divisors`, whose result is recorded below.
-/

public section

universe u

/-- Exercise 2.11.3: if `f` and `g` are multiplicative arithmetic functions
(`f.IsMultiplicative`, `g.IsMultiplicative`), then their Dirichlet product `f * g` is
multiplicative. Here `*` on `ArithmeticFunction R` is the source's `f ⋆ g`, and mathlib's
canonical `ArithmeticFunction.IsMultiplicative.mul` states the same fact. -/
theorem ArithmeticFunction.IsMultiplicative.dirichletProduct_isMultiplicative
    {R : Type u} [CommSemiring R] {f g : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) :
    (f * g).IsMultiplicative :=
  sorry

end

namespace ArithmeticFunction

/-- Formula bridge for Exercise 2.11.3: at a positive index, the Dirichlet product `f * g` is
the source divisor sum `∑ d ∈ n.divisors, f d * g (n / d)` (Definition 2.11.2). -/
public theorem mul_apply_divisors_eq {R : Type u} [Semiring R]
    (f g : ArithmeticFunction R) {n : ℕ} (hn : 0 < n) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) :=
  dirichletProduct_apply_divisors f g n hn

end ArithmeticFunction

#check @ArithmeticFunction.IsMultiplicative
#check @ArithmeticFunction.IsMultiplicative.mul
#check @ArithmeticFunction.mul_apply
#check @ArithmeticFunction.dirichletProduct_apply_divisors
