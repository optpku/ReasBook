/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Exercise 7.4.1: polynomials over an infinite integral domain are their functions

Shoup, Exercise 7.16: let `D` be an infinite integral domain and `g h ∈ D[X]`. If
`g(x) = h(x)` for all `x ∈ D`, then `g = h`; hence over an infinite integral domain there is a
one-to-one correspondence between polynomials over `D` and polynomial functions on `D`.

Mathlib owns the pointwise uniqueness statement as `Polynomial.funext`. The labeled entries below
check that theorem and state the one-to-one correspondence as an algebra equivalence between `D[X]`
and the range of the canonical evaluation map `g ↦ (x ↦ g.eval x)`, whose elements are exactly the
polynomial functions on `D`. All maps below are explicit data; the Prop-valued obligations are
deferred with `sorry` in this statement stage.
-/

@[expose] public section

universe u

namespace Polynomial

/-- The canonical evaluation map `R[X] ⟶ (R → R)` sending a polynomial `g` to the polynomial
function `x ↦ g.eval x`. Its range is the algebra of polynomial functions on `R`. -/
noncomputable def polynomialEvaluationHom (R : Type u) [CommRing R] :
    Polynomial R →ₐ[R] (R → R) :=
  aeval (id : R → R)

/-- `Polynomial.polynomialEvaluationHom` sends `g` to the function `x ↦ g.eval x`. -/
theorem polynomialEvaluationHom_apply {R : Type u} [CommRing R] (g : Polynomial R) (x : R) :
    polynomialEvaluationHom R g x = g.eval x :=
  sorry

/-- The evaluation map `R[X] ⟶ (R → R)` viewed as an algebra homomorphism onto its range, which
is the algebra of polynomial functions on `R`. -/
noncomputable def polynomialEvaluationRangeHom (R : Type u) [CommRing R] :
    Polynomial R →ₐ[R] (polynomialEvaluationHom R).range :=
  AlgHom.codRestrict (polynomialEvaluationHom R) (polynomialEvaluationHom R).range
    (fun g ↦ ⟨g, rfl⟩)

/-- `Polynomial.polynomialEvaluationRangeHom` sends `g` to the polynomial function
`x ↦ g.eval x`. -/
theorem polynomialEvaluationRangeHom_apply {R : Type u} [CommRing R] (g : Polynomial R)
    (x : R) :
    ((polynomialEvaluationRangeHom R g : (polynomialEvaluationHom R).range) : R → R) x =
      g.eval x :=
  sorry

/-- Exercise 7.4.1. Let `D` be an infinite integral domain and `g h ∈ D[X]`. If `g(x) = h(x)`
for all `x ∈ D`, then `g = h`: evaluation is injective on `D[X]`, so distinct polynomials
determine distinct polynomial functions. -/
theorem polynomial_eval_eq_of_forall_eval_eq {R : Type u} [CommRing R] [IsDomain R] [Infinite R]
    (g h : Polynomial R) (hgh : ∀ x : R, g.eval x = h.eval x) : g = h :=
  sorry

/-- Evaluation on `D[X]` over an infinite integral domain `D` is injective: distinct polynomials
determine distinct polynomial functions. -/
theorem polynomialEvaluationRangeHom_injective {R : Type u} [CommRing R] [IsDomain R]
    [Infinite R] : Function.Injective (polynomialEvaluationRangeHom R) :=
  sorry

/-- The evaluation map `R[X] ⟶ (R → R)` is surjective onto its range. -/
theorem polynomialEvaluationRangeHom_surjective {R : Type u} [CommRing R] :
    Function.Surjective (polynomialEvaluationRangeHom R) :=
  sorry

/-- Over an infinite integral domain `D`, there is a one-to-one correspondence between
polynomials over `D` and polynomial functions on `D`: the algebra equivalence
`D[X] ≃ₐ[D] polynomial functions`, sending `g` to the function `x ↦ g.eval x`. -/
noncomputable def polynomialEvaluationEquiv (R : Type u) [CommRing R] [IsDomain R] [Infinite R] :
    Polynomial R ≃ₐ[R] (polynomialEvaluationHom R).range :=
  AlgEquiv.ofBijective (polynomialEvaluationRangeHom R)
    ⟨polynomialEvaluationRangeHom_injective, polynomialEvaluationRangeHom_surjective⟩

/-- `Polynomial.polynomialEvaluationEquiv R` is an algebra equivalence whose underlying map is
`Polynomial.polynomialEvaluationRangeHom R`. -/
theorem polynomialEvaluationEquiv_toAlgHom {R : Type u} [CommRing R] [IsDomain R] [Infinite R] :
    (polynomialEvaluationEquiv R : Polynomial R →ₐ[R] (polynomialEvaluationHom R).range) =
      polynomialEvaluationRangeHom R :=
  sorry

/-- `Polynomial.polynomialEvaluationEquiv` sends `g` to the polynomial function `x ↦ g.eval x`. -/
theorem polynomialEvaluationEquiv_apply {R : Type u} [CommRing R] [IsDomain R] [Infinite R]
    (g : Polynomial R) (x : R) :
    ((polynomialEvaluationEquiv R g : (polynomialEvaluationHom R).range) : R → R) x =
      g.eval x :=
  sorry

end Polynomial

end

/-
Mathlib's canonical pointwise uniqueness law for polynomials over an infinite integral domain:
the implication `(∀ x, g(x) = h(x)) → g = h` is exactly the source's statement, with the weaker
ambient hypothesis `[Infinite R]`.
-/
#check @Polynomial.funext
