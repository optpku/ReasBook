/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Algebra.GroupWithZero.Invertible

/-!
# Exercise 2.11.8 (source Exercise 2.54): the Dirichlet inverse

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 67.





Translation dictionary used below: an arithmetic function is `ArithmeticFunction R` (a function
`ℕ → R` vanishing at `0`); Dirichlet convolution `⋆` is the monoid multiplication `*` of the
Dirichlet ring; the identity `I` is `1`; and "`f` has a Dirichlet inverse" means `IsUnit f`. The
source works over `ℝ`, a field, so the existence theorem is stated over `[DivisionRing R]` (a
division ring, including fields), where the source hypothesis `f 1 ≠ 0` is exactly an invertibility
condition on `f 1`; the obstruction clause and the characteristic criterion are stated over the
canonical mathlib layer `[CommRing R]`.

The canonical owners are mathlib's `ArithmeticFunction.dirichletInverse _ _` together with
`ArithmeticFunction.self_mul_dirichletInverse` and
`ArithmeticFunction.dirichletInverse_mul_self`, which construct and verify the inverse from an
`Invertible (f 1)` witness; the reduction from the source condition `f 1 ≠ 0` to that witness over
a field uses `invertibleOfNonzero`. The canonical characteristic criterion is
`ArithmeticFunction.isUnit_iff_isUnit_apply_one`; the labeled entries recover the source's
exist-unique phrasing from these owners, and the criterion itself is recovered rather than
redeclared. Note that `ArithmeticFunction ℤ` carries only a `Monoid`/`CommMonoid` structure (no
`Inv`), so the concrete inverse is exposed through `dirichletInverse` and `IsUnit`, not through a
notation `f⁻¹`.
-/

universe u
public section

open ArithmeticFunction

namespace ArithmeticFunction

/-- Exercise 2.11.8 (1): over a division ring/field (the source works over `ℝ`), if the arithmetic
function `f` satisfies the source condition `f 1 ≠ 0`, then there is a unique arithmetic function
`g`, the *Dirichlet inverse* of `f`, with `f * g = 1`. Both the existence and the uniqueness come
from the canonical owner `ArithmeticFunction.dirichletInverse`: existence uses the
`Invertible (f 1)` witness obtained from `f 1 ≠ 0` by `invertibleOfNonzero`, and uniqueness follows
because two right
inverses of `f` in a monoid coincide with the two-sided inverse of the unit `f`. -/
theorem existsUnique_dirichletInverse_mul_eq_one {R : Type u} [DivisionRing R]
    (f : ArithmeticFunction R) (hf : f 1 ≠ 0) :
    ∃! g : ArithmeticFunction R, f * g = 1 :=
  sorry

/-- Exercise 2.11.8 (2): the source's "if `f 1 = 0`, then `f` has no Dirichlet inverse". Over a
nontrivial commutative ring, `f 1 = 0` forces `f` to be a nonunit of the Dirichlet ring, so no `g`
satisfies `f * g = 1`. This is the contrapositive companion of the canonical criterion
`ArithmeticFunction.isUnit_iff_isUnit_apply_one`. -/
theorem not_isUnit_of_apply_one_eq_zero {R : Type u} [CommRing R] [Nontrivial R]
    {f : ArithmeticFunction R}
    (hf : f 1 = 0) :
    ¬ IsUnit f :=
  sorry

/-- Exercise 2.11.8 (3): companion routed through the source's `Invertible`-free condition. This is
the source's `f 1 ≠ 0` hypothesis applied to mathlib's canonical constructor
`ArithmeticFunction.dirichletInverse`: over a division ring, `invertibleOfNonzero` turns the
source condition into the `Invertible (f 1)` witness that `dirichletInverse` and its verification
lemma `ArithmeticFunction.self_mul_dirichletInverse` require. -/
theorem mul_dirichletInverse_eq_one {K : Type u} [DivisionRing K] (f : ArithmeticFunction K)
    (hf : f 1 ≠ 0) :
    f * dirichletInverse f (invertibleOfNonzero hf) = 1 :=
  sorry

end ArithmeticFunction


-- Canonical mathlib owners underlying Exercise 2.11.8: the Dirichlet inverse as computable data,
-- its two-sided verification lemmas, the characteristic `IsUnit` criterion, and the
-- nonzero-to-`Invertible` bridge used to reduce the source's `f 1 ≠ 0` hypothesis.
#check ArithmeticFunction.dirichletInverse
#check ArithmeticFunction.self_mul_dirichletInverse
#check ArithmeticFunction.dirichletInverse_mul_self
#check ArithmeticFunction.isUnit_iff_isUnit_apply_one
#check ArithmeticFunction.mul_apply_one
#check invertibleOfNonzero
#check ArithmeticFunction.mul_dirichletInverse_eq_one
