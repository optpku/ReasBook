/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_4_3

/-!
# Definition 7.4.9: evaluating a polynomial in several variables at a tuple

Shoup, §7.2.4 "Multi-variate polynomials": just as polynomials in a single variable define
polynomial functions `R → R`, polynomials in several variables define polynomial functions
`Eⁿ → E`. If `R` is a subring of `E`, `g ∈ R[X₁,…,Xₙ]`, and `α₁,…,αₙ ∈ E`, then
`g(α₁,…,αₙ) ∈ E` is the element obtained by substituting `αᵢ` for `Xᵢ` in `g`.

The source's subring is an explicit datum `Rsub : Subring E`, so that
`g ∈ Rsub[X₁,…,Xₙ]` is `MvPolynomial σ Rsub`; the canonical mathlib owner of
the value `g(α₁,…,αₙ)` is `MvPolynomial.eval₂` applied to the subring inclusion
`Subring.subtype Rsub`. The source's `n` variables are encoded by an index type `σ`; when the
cardinality `n` is used explicitly, pair it with an equivalence `σ ≃ Fin n`. The source's remark
that the single-variable Theorem 7.4.3 carries over is exposed by the atomic companion laws
`evalAt_indeterminate` (substitution), `evalAt_C` (constants), `evalAt_add` and `evalAt_mul`
(multivariate analogues of `Ch7.theorem_7_4_3_eval_add` and `Ch7.theorem_7_4_3_eval_mul`). The
bundled multiplicative evaluation map is `evalAtHom`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v w

namespace Ch7

open MvPolynomial

/-- Definition 7.4.9. For a subring `Rsub : Subring E` of `E`, a multivariate polynomial
`g ∈ MvPolynomial σ Rsub` indexed by `σ`, and a tuple of values `α : σ → E`, the element
`g(α₁,…,αₙ) ∈ E` obtained by substituting `αᵢ` for `Xᵢ` in `g`. Concretely it is
`MvPolynomial.eval₂ (Subring.subtype Rsub) α g`. The function `α ↦ evalAt Rsub α g` is the
polynomial function defined by `g`. -/
noncomputable abbrev evalAt {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (g : MvPolynomial σ Rsub) : E :=
  MvPolynomial.eval₂ (Subring.subtype Rsub) α g

/-- The defining equation of `evalAt`: the value `g(α₁,…,αₙ)` is the substitution of `αᵢ` for
`Xᵢ`, `MvPolynomial.eval₂ (Subring.subtype Rsub) α g`. -/
theorem evalAt_def {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (g : MvPolynomial σ Rsub) :
    evalAt Rsub α g = MvPolynomial.eval₂ (Subring.subtype Rsub) α g :=
  sorry

/-- Substitution into a single variable: `Xᵢ (α₁,…,αₙ) = αᵢ`. -/
theorem evalAt_indeterminate {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (i : σ) :
    evalAt Rsub α (MvPolynomial.X i) = α i :=
  sorry

/-- Substitution into a constant coefficient `c ∈ R`: `(C c)(α₁,…,αₙ) = c`, the image of `c`
under the subring inclusion `Subring.subtype Rsub : Rsub →+* E`. This is the multivariate
analogue of Theorem 7.4.3 (3). -/
theorem evalAt_C {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (c : Rsub) :
    evalAt Rsub α (MvPolynomial.C c) = Subring.subtype Rsub c :=
  sorry

/-- Multi-variate evaluation is additive: `(g + h)(α₁,…,αₙ) = g(α₁,…,αₙ) + h(α₁,…,αₙ)`, the
multivariate analogue of Theorem 7.4.3 (1). -/
theorem evalAt_add {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (g h : MvPolynomial σ Rsub) :
    evalAt Rsub α (g + h) = evalAt Rsub α g + evalAt Rsub α h :=
  sorry

/-- Multi-variate evaluation is multiplicative: `(g * h)(α₁,…,αₙ) = g(α₁,…,αₙ) * h(α₁,…,αₙ)`,
the multivariate analogue of Theorem 7.4.3 (2). With commutative coefficient and value rings no
commutation hypothesis is needed. -/
theorem evalAt_mul {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (g h : MvPolynomial σ Rsub) :
    evalAt Rsub α (g * h) = evalAt Rsub α g * evalAt Rsub α h :=
  sorry

/-- The bundled multiplicative evaluation map `g ↦ (α ↦ g(α₁,…,αₙ))` as a ring homomorphism
`MvPolynomial σ Rsub →+* E` over the subring inclusion `Subring.subtype Rsub`. -/
noncomputable def evalAtHom {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) : MvPolynomial σ Rsub →+* E :=
  MvPolynomial.eval₂Hom (Subring.subtype Rsub) α

/-- The specification of the bundled evaluation map: `evalAtHom Rsub α` is evaluation at the
tuple `α`, i.e. `evalAtHom Rsub α g = g(α₁,…,αₙ)`. -/
theorem evalAtHom_apply {E : Type w} [CommRing E] {σ : Type v}
    (Rsub : Subring E) (α : σ → E) (g : MvPolynomial σ Rsub) :
    evalAtHom Rsub α g = evalAt Rsub α g :=
  sorry

end Ch7

end

/- Main labeled entry for this item: Definition 7.4.9. For a subring `R ⊆ E`, a multivariate
polynomial `g ∈ R[Xᵢ]`, and values `α₁,…,αₙ ∈ E`, the value `g(α₁,…,αₙ)` is the substitution of
`αᵢ` for `Xᵢ`, `Ch7.evalAt R α g = MvPolynomial.eval₂ (Subring.subtype R) α g`, with the companion
laws `Ch7.evalAt_indeterminate`, `Ch7.evalAt_C`, `Ch7.evalAt_add`, `Ch7.evalAt_mul`, and the bundled map
`Ch7.evalAtHom` above. -/
#check @MvPolynomial.eval₂
#check @MvPolynomial.eval₂Hom
#check @MvPolynomial.eval₂_eq
#check @MvPolynomial.eval₂_X
#check @MvPolynomial.eval₂_C
#check @MvPolynomial.eval₂_add
#check @MvPolynomial.eval₂_mul
#check @Subring.subtype
#check @Ch7.theorem_7_4_3_eval_add
#check @Ch7.theorem_7_4_3_eval_mul
#check @Ch7.theorem_7_4_3_eval_C
#check @Ch7.evalAt
#check @Ch7.evalAt_indeterminate
#check @Ch7.evalAt_C
#check @Ch7.evalAt_add
#check @Ch7.evalAt_mul
#check @Ch7.evalAtHom
