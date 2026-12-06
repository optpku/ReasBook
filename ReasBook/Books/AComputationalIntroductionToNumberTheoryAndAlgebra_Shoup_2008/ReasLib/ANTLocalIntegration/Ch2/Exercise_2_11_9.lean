/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_11_8
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Algebra.GroupWithZero.Invertible

/-!
# Exercise 2.11.9 (source Exercise 2.55): multiplicativity of the Dirichlet inverse

Source (Shoup, Exercise 2.55, §2.9 "Summations over divisors"): if `f` is a multiplicative
function, then so is its Dirichlet inverse `g`, as constructed in Exercise 2.54 (Exercise 2.11.8
here). The source works with values in `ℝ`; the statements below keep the value type as an
arbitrary commutative ring `R`, so `R = ℝ` and `R = ℂ` are instances.

Translation dictionary used below: "multiplicative" is mathlib's
`ArithmeticFunction.IsMultiplicative` (a predicate on `ArithmeticFunction R`), and the concrete
Dirichlet inverse is the term `ArithmeticFunction.dirichletInverse f finv`, where
`finv : Invertible (f 1)` is mathlib's canonical hypothesis for the inverse, identified in
Exercise 2.11.8 with the source condition `f 1 ≠ 0`. The inverse is not a unit notation `f⁻¹`:
`ArithmeticFunction R` carries no `Inv` instance, so the inverse is always referred to through
`dirichletInverse` (its `f * dirichletInverse f finv = 1` property is
`ArithmeticFunction.self_mul_dirichletInverse`).
-/

universe u
public section

open ArithmeticFunction

namespace ArithmeticFunction.IsMultiplicative

/-- Exercise 2.11.9 (1): if `f : ArithmeticFunction R` is multiplicative and `finv` is an inverse
of the value `f 1`, then the Dirichlet inverse `dirichletInverse f finv` is again multiplicative.
This is the canonical `Invertible`-parametrized form of the source statement, with values in a
commutative ring `R` (the source case is `R = ℝ`). -/
theorem dirichletInverse {R : Type u} [CommRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (finv : Invertible (f 1)) :
    (ArithmeticFunction.dirichletInverse f finv).IsMultiplicative :=
  sorry

/-- Exercise 2.11.9 (2): over a division ring, the source form of the statement: if the
multiplicative function `f` satisfies the Exercise 2.11.8 hypothesis `f 1 ≠ 0`, then its
Dirichlet inverse is multiplicative. The hypothesis `h1` is the source hypothesis verbatim
(over a field it is moreover implied by `hf.map_one`); it supplies the `Invertible (f 1)` witness
through `invertibleOfNonzero`, which is available over a division ring, so this source-facing
bridge is stated over `[DivisionRing R]`. -/
theorem dirichletInverse_of_ne_zero {R : Type u} [DivisionRing R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (h1 : f 1 ≠ 0) :
    (ArithmeticFunction.dirichletInverse f (invertibleOfNonzero h1)).IsMultiplicative :=
  sorry

end ArithmeticFunction.IsMultiplicative

end

-- Canonical mathlib owners and the new companion theorems: the multiplicativity predicate, the
-- concrete Dirichlet inverse and its value formulas, the verification `f * g = 1`, the
-- nonzero-to-`Invertible` bridge, and the two labeled statements of Exercise 2.11.9.
#check ArithmeticFunction.IsMultiplicative
#check ArithmeticFunction.dirichletInverse
#check ArithmeticFunction.dirichletInverseFun_apply_one
#check ArithmeticFunction.dirichletInverseFun_apply_ne
#check ArithmeticFunction.self_mul_dirichletInverse
#check invertibleOfNonzero
#check ArithmeticFunction.IsMultiplicative.dirichletInverse
#check ArithmeticFunction.IsMultiplicative.dirichletInverse_of_ne_zero
