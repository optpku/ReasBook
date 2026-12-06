/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-!
# The §20.4 Cantor–Zassenhaus standing hypothesis: square-free input

This module is the reusable foundation for `Ch20/Assumption_20_4_1.lean` (source Assumption 20.4.1,
§20.4 "Factoring polynomials: the Cantor–Zassenhaus algorithm" of Shoup, *A Computational
Introduction to Number Theory and Algebra*). The source states the standing hypothesis of the
Cantor–Zassenhaus factorization algorithm:

> We shall assume that the input polynomial is square-free, using Algorithm SFD in §20.3 as a
> preprocessing step, if necessary.

Recall the source's definition (§19, "square-free"): a nonzero polynomial `f ∈ F[X]` is
*square-free* if it is not divisible by the square of any polynomial of degree greater than zero.
For nonzero `f` this agrees with mathlib's `Squarefree f` on `F[X]`, so the canonical mathematical
owner is reused verbatim and this module only names the §20.4 hypothesis and records its normal forms
(unfolding, introduction, projection, and the source's `ℓ > 0` reading of a nonconstant square-free
input). The zero polynomial is excluded: `Squarefree 0` is false, whereas the source reading
`∀ g, 0 < g.natDegree → ¬ g ^ 2 ∣ 0` holds vacuously.

The two-stage structure of the algorithm (Distinct Degree Factorization, then Equal Degree
Factorization) is described in prose by the source and is owned by the later §20.4 algorithm items;
it is not restated here and no algorithm or complexity statement is invented.
-/

public section

universe u

namespace EdFComplexity

/-- The §20.4 Cantor–Zassenhaus standing hypothesis on the input polynomial `f`: `f` is square-free,
reusing the canonical mathlib owner `Squarefree f` on `R[X]`. For nonzero `f` this matches the
source's §19 definition, i.e. `f` is not divisible by the square of any polynomial of positive degree
(see `isSquarefreeInput_iff_no_positive_degree_sq_dvd`). In particular a square-free input is
nonzero, since `Squarefree 0` is false. -/
abbrev IsSquarefreeInput {R : Type u} [CommRing R] (f : Polynomial R) : Prop := Squarefree f

/-- Spec/normal form: the §20.4 hypothesis `IsSquarefreeInput f` holds exactly when the canonical
mathlib predicate `Squarefree f` holds, so downstream items can rewrite between the source-facing
hypothesis and the library owner. -/
theorem isSquarefreeInput_iff {R : Type u} [CommRing R] (f : Polynomial R) :
    IsSquarefreeInput f ↔ Squarefree f :=
  Iff.rfl

/-- Introduction bridge: a proof `Squarefree f` of the canonical library predicate builds the
§20.4 standing hypothesis `IsSquarefreeInput f`. -/
theorem isSquarefreeInput_of_squarefree {R : Type u} [CommRing R] {f : Polynomial R}
    (h : Squarefree f) :
    IsSquarefreeInput f :=
  h

/-- Projection normal form: the §20.4 standing hypothesis supplies the canonical mathlib predicate
`Squarefree f`, which is what downstream proofs of the Cantor–Zassenhaus items consume. -/
theorem IsSquarefreeInput.squarefree {R : Type u} [CommRing R] {f : Polynomial R}
    (h : IsSquarefreeInput f) : Squarefree f :=
  h

/-- Degree side condition for a nonzero square-free input over a field `F`: if `0 ≠ f : F[X]` is
square-free (matching the source's §19 reading for nonzero `f`: no square of a polynomial of degree
greater than zero divides `f`), then `f` is nonconstant, i.e. `0 < f.natDegree`. This is the `ℓ > 0` condition that the §20.4
items carry, kept separate from the §20.4 hypothesis; monicity is not assumed. -/
theorem IsSquarefreeInput.degree_pos {F : Type u} [Field F] {f : Polynomial F}
    (h : IsSquarefreeInput f)
    (hf : f ≠ 0) : 0 < f.natDegree :=
  sorry

/-- The §19 definition of square-freeness over a field, in polynomial-degree form for a *nonzero*
`f`: `f : F[X]` with `0 ≠ f` is square-free iff no `g : F[X]` with `0 < g.natDegree` has
`g ^ 2 ∣ f`, i.e. for all `g`, `0 < g.natDegree → ¬ g ^ 2 ∣ f`. This is the source phrase "not
divisible by the square of any polynomial of degree greater than zero", packaged as a rewrite lemma
against `Squarefree`; it uses the positive-degree `natDegree` formulation, not irreducible divisors.
The hypothesis `f ≠ 0` is necessary: at `f = 0` the right-hand side holds vacuously while
`Squarefree 0` is false. -/
theorem isSquarefreeInput_iff_no_positive_degree_sq_dvd {F : Type u} [Field F]
    {f : Polynomial F} (hf : f ≠ 0) :
    IsSquarefreeInput f ↔ ∀ g : Polynomial F, 0 < g.natDegree → ¬ g ^ 2 ∣ f :=
  sorry

/-- Contrapositive/constructive form of the source reading of square-freeness for a *nonzero*
`f : F[X]`: if `0 ≠ f` is not square-free, some positive-degree polynomial `g` has square dividing
`f`. The hypothesis `f ≠ 0` is necessary; it matches the source setting, and at `f = 0` no
positive-degree polynomial divides `f`. -/
theorem exists_squareDivisor_of_not_isSquarefreeInput {F : Type u} [Field F]
    {f : Polynomial F} (hf : f ≠ 0) (h : ¬ IsSquarefreeInput f) :
    ∃ g : Polynomial F, 0 < g.natDegree ∧ g ^ 2 ∣ f :=
  sorry

end EdFComplexity

end
