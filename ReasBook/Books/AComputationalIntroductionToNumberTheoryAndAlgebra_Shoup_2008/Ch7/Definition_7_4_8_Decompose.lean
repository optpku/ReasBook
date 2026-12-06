/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Splitting off one indeterminate of a multivariate polynomial

For a polynomial `g ∈ R[X₁, …, Xₙ]` and an index `i`, this module gives the view of `g` as a
polynomial in `Xᵢ` over `R[X_j]_{j ≠ i}`, and the degree `deg_{Xᵢ}(g)` of `g` in `Xᵢ`.

The view `decomposeAlgEquiv R i` is mathlib's adjoin-one-indeterminate algebra equivalence
`MvPolynomial.optionEquivLeft`, conjugated by the index identification
`Equiv.optionSubtypeNe i : Option {j // j ≠ i} ≃ σ`. The degree `degreeIn i` is mathlib's
`MvPolynomial.degreeOf i`, which is independent of any ordering of the indeterminates.
-/

public section

universe u

namespace Ch7

/-- The index identification `Option {j // j ≠ i} ≃ σ` sending `none` to `i` and `some j` to `j`.
It identifies the variables of `R[Xᵢ, (X_j)_{j ≠ i}]` with the variables of `R[X₁, …, Xₙ]`. -/
noncomputable def optionSubtypeEquiv {σ : Type u} [DecidableEq σ] (i : σ) :
    Option {j : σ // j ≠ i} ≃ σ :=
  Equiv.optionSubtypeNe i

/-- `Ch7.optionSubtypeEquiv` sends `none` (the distinguished variable `Xᵢ`) to `i`. -/
theorem optionSubtypeEquiv_none {σ : Type u} [DecidableEq σ] (i : σ) :
    optionSubtypeEquiv i none = i :=
  sorry

/-- `Ch7.optionSubtypeEquiv` sends `some j` (a variable `X_j` with `j ≠ i`) to `j`. -/
theorem optionSubtypeEquiv_some {σ : Type u} [DecidableEq σ] (i : σ) (j : {j : σ // j ≠ i}) :
    optionSubtypeEquiv i (some j) = j.1 :=
  sorry

/-- The index identification is the canonical `Equiv.optionSubtypeNe`, so its value is the
mathlib owner rather than a new choice of identification. -/
theorem optionSubtypeEquiv_eq {σ : Type u} [DecidableEq σ] (i : σ) :
    optionSubtypeEquiv i = Equiv.optionSubtypeNe i :=
  sorry

/-- For `g ∈ R[X₁, …, Xₙ]` and an index `i`, the view of `g` as a polynomial in `Xᵢ` with
coefficients in `R[X_j]_{j ≠ i}`: the algebra equivalence obtained from
`MvPolynomial.optionEquivLeft` by the index identification `Option {j // j ≠ i} ≃ σ`. -/
noncomputable def decomposeAlgEquiv (R : Type u) {σ : Type u} [CommSemiring R] [DecidableEq σ]
    (i : σ) :
    MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {j : σ // j ≠ i} R) :=
  (MvPolynomial.renameEquiv R (optionSubtypeEquiv i).symm).trans
    (MvPolynomial.optionEquivLeft R {j : σ // j ≠ i})

/-- Value law for the one-variable view: `decomposeAlgEquiv R i` is the index reidentification
followed by `MvPolynomial.optionEquivLeft`. -/
theorem decomposeAlgEquiv_apply (R : Type u) {σ : Type u} [CommSemiring R] [DecidableEq σ]
    (i : σ) (g : MvPolynomial σ R) :
    decomposeAlgEquiv R i g =
      MvPolynomial.optionEquivLeft R {j : σ // j ≠ i}
        (MvPolynomial.renameEquiv R (optionSubtypeEquiv i).symm g) :=
  sorry

/-- Generator law for the view: the distinguished variable `Xᵢ` becomes the polynomial variable
`Polynomial.X`. -/
theorem decomposeAlgEquiv_X_self (R : Type u) {σ : Type u} [CommSemiring R] [DecidableEq σ]
    (i : σ) :
    decomposeAlgEquiv R i (MvPolynomial.X i) = Polynomial.X :=
  sorry

/-- Generator law for the view: a variable `X_j` with `j ≠ i` becomes the constant polynomial
`Polynomial.C X_j` whose coefficient is the corresponding variable of the remaining variables. -/
theorem decomposeAlgEquiv_X_other (R : Type u) {σ : Type u} [CommSemiring R] [DecidableEq σ]
    (i : σ) (j : σ) (h : j ≠ i) :
    decomposeAlgEquiv R i (MvPolynomial.X j) =
      Polynomial.C (MvPolynomial.X (⟨j, h⟩ : {j : σ // j ≠ i})) :=
  sorry

/-- Generator law for the view: the base-ring constants are sent to the constant polynomials
`Polynomial.C (MvPolynomial.C a)`. -/
theorem decomposeAlgEquiv_C (R : Type u) {σ : Type u} [CommSemiring R] [DecidableEq σ]
    (i : σ) (a : R) :
    decomposeAlgEquiv R i (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a : MvPolynomial {j : σ // j ≠ i} R) :=
  sorry

/-- The degree `deg_{Xᵢ}(g)` of `g ∈ R[X₁, …, Xₙ]` in the variable `Xᵢ`: the degree of `g` when
viewed as a polynomial in `Xᵢ` over `R[X_j]_{j ≠ i}`. It is mathlib's `MvPolynomial.degreeOf`,
which is independent of any order of the indeterminates. -/
noncomputable def degreeIn (R : Type u) {σ : Type u} [CommSemiring R] (i : σ)
    (g : MvPolynomial σ R) : ℕ :=
  g.degreeOf i

/-- The degree `degreeIn` is mathlib's `MvPolynomial.degreeOf`, so the two agree as values. -/
theorem degreeIn_apply (R : Type u) {σ : Type u} [CommSemiring R] (i : σ)
    (g : MvPolynomial σ R) :
    degreeIn R i g = g.degreeOf i :=
  sorry

/-- The definition of `deg_{Xᵢ}` read through the one-variable view: the degree of `g` in `Xᵢ` is
the ordinary polynomial degree of `decomposeAlgEquiv R i g`. -/
theorem degreeIn_eq_natDegree_decompose (R : Type u) {σ : Type u} [CommSemiring R]
    [DecidableEq σ] (i : σ) (g : MvPolynomial σ R) :
    degreeIn R i g = (decomposeAlgEquiv R i g).natDegree :=
  sorry

end Ch7

end
