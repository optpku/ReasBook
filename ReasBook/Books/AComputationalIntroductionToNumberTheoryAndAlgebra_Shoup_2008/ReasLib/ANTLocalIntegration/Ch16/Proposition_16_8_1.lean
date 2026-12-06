/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Proposition 16.8.1: reduction modulo a non-zero polynomial

Source (Shoup, §16.4, p. 435; source Theorem 16.17). Let `g, f ∈ F[X]` with `f ≠ 0`. There
exists a unique `z ∈ F[X]` such that `z ≡ g (mod f)` and `deg z < deg f`, namely
`z := g mod f`.

Translation. Throughout §16.4, `F` is a field. Congruence modulo `f` is the chapter's
`Ch16.PolynomialModEq`, i.e. congruence modulo `Ideal.span {f}`, and `g mod f` is mathlib's
field-polynomial remainder `Polynomial.%`, which is defined for every divisor by normalizing
with its leading coefficient. The degree bound is stated with the `WithBot ℕ`-valued
`Polynomial.degree`, matching the source convention `deg 0 = -∞`.
-/

@[expose] public section

open Polynomial

variable {F : Type u} [Field F]

namespace Ch16

/-- Proposition 16.8.1 (Shoup, §16.4, p. 435; source Theorem 16.17). Let `g, f ∈ F[X]` with
`f ≠ 0`. There exists a unique `z ∈ F[X]` such that `z ≡ g (mod f)` and `deg z < deg f`,
namely `z := g mod f`. -/
theorem existsUnique_polynomialModEq_degree_lt {g f : F[X]} (hf : f ≠ 0) :
    ∃! z : F[X], PolynomialModEq f z g ∧ z.degree < f.degree :=
  sorry

/-- The canonical field-polynomial remainder `g % f` is congruent to `g` modulo a non-zero
polynomial `f`. -/
theorem polynomialModEq_mod (g : F[X]) {f : F[X]} (hf : f ≠ 0) :
    PolynomialModEq f (g % f) g :=
  sorry

/-- Uniqueness form of Proposition 16.8.1: any polynomial `z` congruent to `g` modulo `f` whose
degree is below `deg f` is the canonical remainder `g % f`. The degree bound applies to
`z - g % f`, which is divisible by `f` and has degree below `deg f`, hence is zero. -/
theorem eq_mod_of_polynomialModEq_degree_lt {g z f : F[X]} (hf : f ≠ 0)
    (hz : PolynomialModEq f z g) (hdeg : z.degree < f.degree) : z = g % f :=
  sorry

end Ch16

end
