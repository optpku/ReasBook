/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_8_Decompose
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Notation_7_4_3

/-!
# Definition 7.4.8: degree in one indeterminate

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 202.




The source's list `X₁, …, X_{i-1}, X_{i+1}, …, Xₙ` of variables is represented by the index set
`{j : σ // j ≠ i}`; the case of `n` variables with `i = 1, …, n` is the instantiation `σ = Fin n`.

The view and the degree are provided by `Ch7.decomposeAlgEquiv` and `Ch7.degreeIn` in
`Ch7.Definition_7_4_8_Decompose`, over mathlib's `MvPolynomial.optionEquivLeft` and
`MvPolynomial.degreeOf`. Below are the source-facing companions: the definitional reading
`deg_{Xᵢ}(g) = natDegree` of the one-variable view, the maximum-over-monomials reading, the
bound characterisation, the order-independence law, and the values on the generators.
-/

public section

universe u

namespace Ch7

/-- Definition 7.4.8. The definition of `deg_{Xᵢ}`: viewing `g ∈ R[X₁, …, Xₙ]` as a polynomial in
`Xᵢ` over `R[X_j]_{j ≠ i}` via `decomposeAlgEquiv R i`, the degree `degreeIn R i g` is the degree of
that one-variable polynomial, i.e. its `Polynomial.natDegree`. -/
theorem degreeIn_eq_natDegree_decompose_definition {σ : Type u} {R : Type u} [CommSemiring R]
    [DecidableEq σ] (i : σ) (g : MvPolynomial σ R) :
    degreeIn R i g = (decomposeAlgEquiv R i g).natDegree :=
  sorry

/-- Definition 7.4.8. The degree `deg_{Xᵢ}(g)` is the maximum of the exponents of `Xᵢ` over the
monomials of `g`. -/
theorem degreeIn_eqSupp {σ : Type u} {R : Type u} [CommSemiring R] (i : σ)
    (g : MvPolynomial σ R) :
    degreeIn R i g = g.support.sup fun s ↦ s i :=
  sorry

/-- Definition 7.4.8. Bound characterisation of `deg_{Xᵢ}`: `deg_{Xᵢ}(g) ≤ d` exactly when the
exponent of `Xᵢ` is at most `d` in every monomial of `g`. -/
theorem degreeIn_le_iff {σ : Type u} {R : Type u} [CommSemiring R] {i : σ}
    {g : MvPolynomial σ R} {d : ℕ} :
    degreeIn R i g ≤ d ↔ ∀ s ∈ g.support, s i ≤ d :=
  sorry

/-- Definition 7.4.8. The order of the indeterminates is not important: for any identification
`e : σ ≃ τ` of the variables and any `g ∈ R[X₁, …, Xₙ]`, the degree of `g` in `Xᵢ` equals the degree
of the renamed polynomial in the renamed variable `e i`. -/
theorem degreeIn_eq_renamed {σ : Type u} {τ : Type u} (R : Type u) [CommSemiring R]
    (e : σ ≃ τ) (i : σ) (g : MvPolynomial σ R) :
    degreeIn R (e i) (MvPolynomial.renameEquiv R e g) = degreeIn R i g :=
  sorry

/-- Definition 7.4.8. A constant polynomial has degree `0` in every indeterminate. -/
theorem degreeIn_C {σ : Type u} {R : Type u} [CommSemiring R] (i : σ) (a : R) :
    degreeIn R i (MvPolynomial.C a) = 0 :=
  sorry

/-- Definition 7.4.8. The indeterminate `Xᵢ` has degree `1` in `Xᵢ`. -/
theorem degreeIn_X_self {σ : Type u} {R : Type u} [CommSemiring R] [Nontrivial R] (i : σ) :
    degreeIn R i (MvPolynomial.X i) = 1 :=
  sorry

theorem degreeInVariableWithBot_eq_degree_decompose {σ : Type u} {R : Type u}
    [CommSemiring R] [DecidableEq σ] (i : σ) (g : MvPolynomial σ R) :
    degreeInVariableWithBot i g = (decomposeAlgEquiv R i g).degree := by
  sorry

end Ch7

end
