/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Notation_7_4_3_DegreeInVariable

/-!
# Notation 7.4.3: `deg_X(g)` and `deg_Y(g)`

Shoup, §7.2.4 "Multi-variate polynomials": for a bivariate polynomial `g` one denotes by
`deg_X(g)` the degree of `g` viewed as a polynomial in `X`, and by `deg_Y(g)` the degree of `g`
viewed as a polynomial in `Y`.

Both denotations are instances of a single canonical notion: the per-indeterminate degree
`MvPolynomial.degreeOf (i : σ) (p : MvPolynomial σ R)` — the degree `deg_{Xᵢ}(g)` of `g` in the
single variable `Xᵢ` — read at the two indeterminates the source names. Following the decision
ladder, this notation item owns no new mathematical definition; the reusable spellings `degX`/`degY`
(and the opt-in `deg_X`/`deg_Y` notation via `open scoped Ch7`) live in
`Ch7.Notation_7_4_3_DegreeInVariable`, and the labeled source-facing entry below is a thin bridge
recording that `deg_X`/`deg_Y` are exactly `MvPolynomial.degreeOf` at `X`/`Y`.

The source's bivariate model is `R[X, Y] = MvPolynomial (S₁ ⊕ S₂) R` with `X = X (Sum.inl ·)` and
`Y = X (Sum.inr ·)`, the bracketing `R[X, Y] ≃ R[X][Y]` matching Remark 7.4.6; the worked example
`ℤ[X, Y]` of Proposition 7.4.2 is the `S₁ = S₂ = Fin 1` case.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u v w

namespace Ch7

open MvPolynomial

/-- Notation 7.4.3 (1). The degree of `g` viewed as a polynomial in the first indeterminate `X`:
the source's `deg_X(g)`. This is mathlib's canonical per-indeterminate degree
`MvPolynomial.degreeOf X g`, the formal owner of "the degree of `g`, viewed as a polynomial in
`X`", exposed through the reusable spelling `Ch7.degX`. -/
noncomputable abbrev notation_7_4_3_degX {R : Type u} {σ : Type v} [CommSemiring R] (X : σ)
    (g : MvPolynomial σ R) : ℕ :=
  g.degreeOf X

/-- Notation 7.4.3 (2). The degree of `g` viewed as a polynomial in the second indeterminate `Y`:
the source's `deg_Y(g)`. This is mathlib's `MvPolynomial.degreeOf Y g`, exposed through the reusable
spelling `Ch7.degY`. -/
noncomputable abbrev notation_7_4_3_degY {R : Type u} {σ : Type v} [CommSemiring R] (Y : σ)
    (g : MvPolynomial σ R) : ℕ :=
  g.degreeOf Y

/-- Notation 7.4.3 (3). In the bivariate model `R[X, Y] = MvPolynomial (S₁ ⊕ S₂) R` with
`X = X (Sum.inl x)` for fixed `x : S₁`, the degree of `g` viewed as a polynomial in `X` is the
per-indeterminate degree `deg_X(g) = MvPolynomial.degreeOf (Sum.inl x) g`. -/
theorem notation_7_4_3_degX_bivariate {R : Type u} {S₁ : Type v} {S₂ : Type w}
    [CommSemiring R] (x : S₁) (g : MvPolynomial (S₁ ⊕ S₂) R) :
    degX (Sum.inl x) g = g.degreeOf (Sum.inl x) :=
  sorry

/-- Notation 7.4.3 (4). In the bivariate model `R[X, Y] = MvPolynomial (S₁ ⊕ S₂) R` with
`Y = X (Sum.inr y)` for fixed `y : S₂`, the degree of `g` viewed as a polynomial in `Y` is the
per-indeterminate degree `deg_Y(g) = MvPolynomial.degreeOf (Sum.inr y) g`. -/
theorem notation_7_4_3_degY_bivariate {R : Type u} {S₁ : Type v} {S₂ : Type w}
    [CommSemiring R] (y : S₂) (g : MvPolynomial (S₁ ⊕ S₂) R) :
    degY (Sum.inr y) g = g.degreeOf (Sum.inr y) :=
  sorry

noncomputable def degreeInVariableWithBot {R : Type u} {σ : Type v}
    [CommSemiring R] (i : σ) (g : MvPolynomial σ R) : WithBot ℕ :=
  by
    classical
    exact if g = 0 then ⊥ else (g.degreeOf i : WithBot ℕ)

theorem degreeInVariableWithBot_zero {R : Type u} {σ : Type v}
    [CommSemiring R] (i : σ) :
    degreeInVariableWithBot i (0 : MvPolynomial σ R) = ⊥ := by
  sorry

theorem degreeInVariableWithBot_eq_degreeOf {R : Type u} {σ : Type v}
    [CommSemiring R] (i : σ) (g : MvPolynomial σ R) (hg : g ≠ 0) :
    degreeInVariableWithBot i g = (g.degreeOf i : WithBot ℕ) := by
  sorry

end Ch7

end

-- The main labeled entry for Notation 7.4.3 is the labeled `#check` block below: reading
-- `deg_X(g)`/`deg_Y(g)` as `MvPolynomial.degreeOf` at an indeterminate is already canonical
-- mathlib. Shipped here are the canonical owner, its characterizing laws, and the item-owned
-- reusable spellings from `Ch7.Notation_7_4_3_DegreeInVariable`.
#check @MvPolynomial.degreeOf
#check @MvPolynomial.degreeOf_def
#check @MvPolynomial.degreeOf_eq_sup
#check @MvPolynomial.degreeOf_C
#check @MvPolynomial.degreeOf_X_self_pow
#check @MvPolynomial.degreeOf_add_le
#check @MvPolynomial.degreeOf_le_iff
#check @MvPolynomial.degreeOf_X
#check @MvPolynomial.X
#check @MvPolynomial.C
#check @Ch7.degX
#check @Ch7.degY
#check @Ch7.degX_eq_degreeOf
#check @Ch7.degY_eq_degreeOf
#check @Ch7.degX_X_pow
#check @Ch7.notation_7_4_3_degX
#check @Ch7.notation_7_4_3_degY
