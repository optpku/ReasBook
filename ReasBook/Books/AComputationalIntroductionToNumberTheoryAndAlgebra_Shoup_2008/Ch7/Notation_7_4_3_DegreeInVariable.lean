/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The per-indeterminate degrees `deg_X` and `deg_Y`

Shoup, §7.2.4 "Multi-variate polynomials": for a bivariate polynomial `g` one writes `deg_X(g)`
for the degree of `g` viewed as a polynomial in `X`, and `deg_Y(g)` for the degree of `g` viewed as
a polynomial in `Y`.

The canonical mathlib owner of that notion is `MvPolynomial.degreeOf (i : σ) (p : MvPolynomial σ R)`,
the degree `deg_{Xᵢ}(g)` of `g` in the single indeterminate `Xᵢ`, whose defining value is the
largest power of `Xᵢ` occurring in `g`. This foundation module records the source's reusable
spellings `degX`/`degY` as the two-variable readings of that owner, so later items of §7.2.4 can
write the degree in a named indeterminate directly. The notation `deg_X`/`deg_Y` for this vocabulary
is opt-in via `open scoped Ch7` and `open scoped MvPolynomial`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v

namespace Ch7

open MvPolynomial

/-- The source's `deg_X(g)`: the degree of `g` viewed as a polynomial in the indeterminate `X`,
i.e. the largest power of `X` occurring in `g`. This is mathlib's `MvPolynomial.degreeOf X g`, so
nothing new is owned here; `X : σ` is an explicit parameter because the source names its
indeterminates. -/
noncomputable abbrev degX {R : Type u} {σ : Type v} [CommSemiring R] (X : σ) (g : MvPolynomial σ R) : ℕ :=
  g.degreeOf X

/-- The source's `deg_Y(g)`: the degree of `g` viewed as a polynomial in the indeterminate `Y`.
This is mathlib's `MvPolynomial.degreeOf Y g`. -/
noncomputable abbrev degY {R : Type u} {σ : Type v} [CommSemiring R] (Y : σ) (g : MvPolynomial σ R) : ℕ :=
  g.degreeOf Y

/-- The defining identification of `deg_X` with the canonical owner `MvPolynomial.degreeOf`. -/
theorem degX_eq_degreeOf {R : Type u} {σ : Type v} [CommSemiring R] (X : σ)
    (g : MvPolynomial σ R) :
    degX X g = g.degreeOf X :=
  sorry

/-- The defining identification of `deg_Y` with the canonical owner `MvPolynomial.degreeOf`. -/
theorem degY_eq_degreeOf {R : Type u} {σ : Type v} [CommSemiring R] (Y : σ)
    (g : MvPolynomial σ R) :
    degY Y g = g.degreeOf Y :=
  sorry

/-- Characterizing value of `deg_X`: the largest power of `X` occurring in `g` is the supremum of
the `X`-exponents of the monomials in the support of `g`. -/
theorem degX_eq_sup {R : Type u} {σ : Type v} [CommSemiring R] (X : σ)
    (g : MvPolynomial σ R) :
    degX X g = g.support.sup fun m ↦ m X :=
  sorry

/-- Characterization of the bound `deg_X(g) ≤ k`: every monomial `m` occurring in `g` has
`X`-exponent at most `k`. -/
theorem degX_le_iff {R : Type u} {σ : Type v} [CommSemiring R] (X : σ)
    (g : MvPolynomial σ R) (k : ℕ) :
    degX X g ≤ k ↔ ∀ m ∈ g.support, m X ≤ k :=
  sorry

/-- The value law matching the source's definition of `deg_X` on monomials: the degree of `X ^ k`
in `X` is `k`. -/
theorem degX_X_pow {R : Type u} {σ : Type v} [CommSemiring R] [Nontrivial R] (X : σ) (k : ℕ) :
    degX X ((MvPolynomial.X X : MvPolynomial σ R) ^ k) = k :=
  sorry

/-- Constants have degree `0` in every indeterminate, in particular `deg_X(c) = deg_Y(c) = 0`. -/
theorem degX_C {R : Type u} {σ : Type v} [CommSemiring R] (X : σ) (c : R) :
    degX X (MvPolynomial.C c : MvPolynomial σ R) = 0 :=
  sorry

/-- The degree in `X` is subadditive: `deg_X(g + h) ≤ max (deg_X(g)) (deg_X(h))`. -/
theorem degX_add_le {R : Type u} {σ : Type v} [CommSemiring R] (X : σ)
    (g h : MvPolynomial σ R) :
    degX X (g + h) ≤ max (degX X g) (degX X h) :=
  sorry

scoped notation "deg_X" => degX
scoped notation "deg_Y" => degY

end Ch7

end
