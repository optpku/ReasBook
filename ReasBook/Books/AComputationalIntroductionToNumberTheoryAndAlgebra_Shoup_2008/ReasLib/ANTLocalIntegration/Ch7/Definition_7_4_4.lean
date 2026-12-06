/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Definition 7.4.4: monomials and the total degree `Deg` of a polynomial

Shoup, §7.2.4 "Multi-variate polynomials": writing a polynomial as in (7.5),
`g = Σ_{0 ≤ i ≤ k, 0 ≤ j ≤ ℓ} a_{ij} X^i Y^j`, the terms `X^i Y^j` are called *monomials*, the
total degree of such a monomial `X^i Y^j` is `i + j`, and for a non-zero `g` the total degree
`Deg(g)` is the maximum total degree among the monomials `X^i Y^j` appearing with non-zero
coefficient `a_{ij}`. The total degree of the zero polynomial is defined to be `-∞`. The bivariate
case is generalized (source, §7.2.4) to `X₁^{e₁}···Xₙ^{eₙ}` with total degree `e₁ + ··· + eₙ`.

Mathlib already owns the numeric total degree on `MvPolynomial σ R`: the canonical owner is
`MvPolynomial.totalDegree : MvPolynomial σ R → ℕ`, the maximum of the exponent sums over the
monomials of `p.support` (`MvPolynomial.totalDegree_eq`), with its monomial laws
`MvPolynomial.totalDegree_monomial` and `MvPolynomial.totalDegree_monomial_le` and the
support-maximum reading `MvPolynomial.le_totalDegree`. The terms `X^i Y^j` are the canonical
`MvPolynomial.monomial s a` for the exponent vector `s : σ →₀ ℕ` recording `i` and `j`; over
`σ = Fin 2` one has `X_0^i · X_1^j` and total degree `i + j = s.sum fun _ e ↦ e`. The monomial
terminology, the monomial total degree and the max-over-support reading are therefore cited in
the labeled `#check` block at the end of this file rather than restated.

The only genuinely new source content is the `-∞` value prescribed on the zero polynomial, encoded
as `(0 : WithBot ℕ)` in the `WithBot ℕ`-valued total degree `Deg`. Its owner is
`Ch7.totalDegreeWithZero`, with the non-zero law `Ch7.totalDegreeWithZero_eq_coe` and the zero law
`Ch7.totalDegreeWithZero_zero`; over `Fin 2` these are exactly the source clauses for `Deg(g)`
and `Deg(0)`. All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

/-- The total degree `Deg` of Shoup, §7.2.4: for a non-zero polynomial it is the maximum total
degree `i + j` among its monomials `X^i Y^j` with non-zero coefficient, and the total degree of
the zero polynomial is `-∞`. This is the `WithBot ℕ` lift `↑MvPolynomial.totalDegree p` of
mathlib's canonical `ℕ`-valued total degree. -/
noncomputable def totalDegreeWithZero {R : Type u} {σ : Type v}
    [CommSemiring R] (p : MvPolynomial σ R) : WithBot ℕ :=
  by
    classical
    exact if p = 0 then ⊥ else (p.totalDegree : WithBot ℕ)

/-- Definition 7.4.4 (2). For the monomial `X₁^{e₁}···Xₙ^{eₙ}` with exponent vector
`s : σ →₀ ℕ` and non-zero coefficient `a ≠ 0`, the total degree is `e₁ + ··· + eₙ`, i.e.
`s.sum fun _ e ↦ e`; in the source's two-variable case `X^i Y^j` this is `i + j`. -/
theorem totalDegreeWithZero_monomial {R : Type u} {σ : Type v} [CommSemiring R]
    (s : σ →₀ ℕ) {a : R} (ha : a ≠ 0) :
    totalDegreeWithZero (MvPolynomial.monomial s a) = (s.sum fun _ e ↦ e : WithBot ℕ) :=
  sorry

/-- Definition 7.4.4 (3). The total degree `Deg(p)` is the maximum total degree among the
monomials of `p` with non-zero coefficient; mathlib's canonical max-over-support owner is
`MvPolynomial.totalDegree`, so `Deg(p) = ↑p.totalDegree` for every `p`. -/
theorem totalDegreeWithZero_eq_coe {R : Type u} {σ : Type v}
    [CommSemiring R] (p : MvPolynomial σ R) (hp : p ≠ 0) :
    totalDegreeWithZero p = (p.totalDegree : WithBot ℕ) :=
  sorry

/-- Definition 7.4.4 (6). The total degree of the zero polynomial is defined to be `-∞`, encoded
as the `WithBot ℕ` zero `(0 : WithBot ℕ)`. -/
@[simp]
theorem totalDegreeWithZero_zero {R : Type u} {σ : Type v} [CommSemiring R] :
    totalDegreeWithZero (0 : MvPolynomial σ R) = ⊥ :=
  sorry

/-- Definition 7.4.4 (3′). For a non-zero polynomial `p`, `Deg(p)` is the maximum of the
monomial total degrees `s.sum fun _ e ↦ e` over the monomials `s` of `p` with non-zero
coefficient, i.e. over the support of `p`. -/
theorem totalDegreeWithZero_eq_support_sup {R : Type u} {σ : Type v} [CommSemiring R]
    (p : MvPolynomial σ R) (hp : p ≠ 0) :
    totalDegreeWithZero p
      = (p.support.sup fun s ↦ s.sum fun _ e ↦ e : WithBot ℕ) :=
  sorry

/-- Definition 7.4.4 (4). The monomials of `p` with non-zero coefficient (the support of `p`)
have total degree at most `Deg(p)`, i.e. at most `p.totalDegree`. -/
theorem monomial_totalDegree_le {R : Type u} {σ : Type v} [CommSemiring R]
    (p : MvPolynomial σ R) {s : σ →₀ ℕ} (hs : s ∈ p.support) :
    s.sum (fun _ e ↦ e) ≤ p.totalDegree :=
  sorry

/-- Definition 7.4.4 (5). For a non-zero `p` some monomial with non-zero coefficient attains
the total degree `p.totalDegree`, so `Deg(p)` really is the maximum among the monomials
appearing with non-zero coefficient. -/
theorem exists_monomial_totalDegree_eq {R : Type u} {σ : Type v} [CommSemiring R]
    (p : MvPolynomial σ R) (hp : p ≠ 0) :
    ∃ s ∈ p.support, s.sum (fun _ e ↦ e) = p.totalDegree :=
  sorry

end Ch7

/-
Definition 7.4.4. Main labeled entry. The source terminology and the monomial total degree are
canonical mathlib notions — monomials are `MvPolynomial.monomial s a`, the total degree of the
monomial with exponent vector `s` is `s.sum fun _ e ↦ e`, and the maximum over monomials with
non-zero coefficient is `MvPolynomial.totalDegree` — so they are recorded in the checks below
rather than restated. The new `-∞`-valued object `Deg` is `Ch7.totalDegreeWithZero`, with laws
(2) `Ch7.totalDegreeWithZero_monomial`, (3) `Ch7.totalDegreeWithZero_eq_coe`,
(3′) `Ch7.totalDegreeWithZero_eq_support_sup`, (4) `Ch7.monomial_totalDegree_le`,
(5) `Ch7.exists_monomial_totalDegree_eq`, (6) `Ch7.totalDegreeWithZero_zero`.
-/
#check @MvPolynomial.monomial
#check @MvPolynomial.totalDegree
#check @MvPolynomial.totalDegree_eq
#check @MvPolynomial.totalDegree_monomial
#check @MvPolynomial.totalDegree_monomial_le
#check @MvPolynomial.le_totalDegree
#check @MvPolynomial.mem_support_iff
#check @MvPolynomial.coeff_monomial
#check @MvPolynomial.totalDegree_zero
#check @Ch7.totalDegreeWithZero
#check @Ch7.totalDegreeWithZero_monomial
#check @Ch7.totalDegreeWithZero_eq_coe
#check @Ch7.totalDegreeWithZero_eq_support_sup
#check @Ch7.monomial_totalDegree_le
#check @Ch7.exists_monomial_totalDegree_eq
#check @Ch7.totalDegreeWithZero_zero

end
