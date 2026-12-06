/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.MvPolynomial.OptionEquiv

/-!
# Remark 7.4.4: a bivariate polynomial displayed in the indeterminate `Y`

Shoup, §7.2.4 "Multi-variate polynomials": a typical element `g ∈ R[X, Y]` "may be written"
`g = Σ_{j=0}^{ℓ} (Σ_{i=0}^{k} aᵢⱼ Xⁱ) Yʲ` (7.4), i.e. read as a polynomial in `Y` whose
coefficients are polynomials in `X`.

The canonical owner of this reading is `MvPolynomial.optionEquivLeft R S₁ :
MvPolynomial (Option S₁) R ≃ₐ[R] Polynomial (MvPolynomial S₁ R)`, which presents `R[X, Y]` as
`(R[X])[Y]`: the index `none` is the distinguished variable `Y`, and the indices `some x` are the
inner variables `X`. The finite bounds `0 ≤ j ≤ ℓ` and `0 ≤ i ≤ k` of (7.4) are formalized by the
support of the outer polynomial and of its `Y`-coefficients.

The sum presentation (7.4) is recorded in the reusable owner
`MvPolynomial.eq_optionEquivLeft_symm_sum`, and the coefficient identity behind its `Yʲ`-blocks
is the mathlib lemma `MvPolynomial.optionEquivLeft_coeff_some_coeff_none`.
-/

public section

universe u v

/-
Remark 7.4.4. A polynomial `g ∈ R[X, Y]`, presented as `g : MvPolynomial (Option S₁) R` with
`Y = X none` and `X = X (some ·)`, may be written as a polynomial in `Y` with coefficients
polynomials in `X`: `g = Σ_{j=0}^{ℓ} (Σ_{i=0}^{k} aᵢⱼ Xⁱ) Yʲ` (7.4), namely `g` is the inverse
`optionEquivLeft`-image of the sum `Σ_{j ∈ supp} C (bⱼ) * Xʲ` of its `Y`-coefficient blocks
`bⱼ = Σ_{i ∈ supp bⱼ} aᵢⱼ Xⁱ` in `Polynomial (MvPolynomial S₁ R)`. The coefficient identity
behind the blocks `bⱼ` is the second check: the coefficient of `Xⁱ Yʲ`, spelled as
`Finsupp.cons i j` with `Y` the index `none`, is the coefficient of `Xⁱ` in the `j`-th
`Y`-coefficient of `optionEquivLeft R S₁ g`.
-/
#check (MvPolynomial.eq_optionEquivLeft_symm_sum :
  ∀ (R : Type u) (S₁ : Type v) [CommSemiring R] (g : MvPolynomial (Option S₁) R),
    g = (MvPolynomial.optionEquivLeft R S₁).symm
      ((MvPolynomial.optionEquivLeft R S₁ g).sum fun j c => Polynomial.C c * Polynomial.X ^ j))
#check (MvPolynomial.optionEquivLeft_coeff_some_coeff_none :
  ∀ (R : Type u) (S₁ : Type v) [CommSemiring R] (n : Option S₁ →₀ ℕ)
    (f : MvPolynomial (Option S₁) R),
    MvPolynomial.coeff n.some
        (Polynomial.coeff (MvPolynomial.optionEquivLeft R S₁ f) (n none)) =
      MvPolynomial.coeff n f)
#check (MvPolynomial.optionEquivLeft_X_none :
  ∀ (R : Type u) (S₁ : Type v) [CommSemiring R],
    MvPolynomial.optionEquivLeft R S₁ (MvPolynomial.X none) = Polynomial.X)
#check (MvPolynomial.optionEquivLeft_X_some :
  ∀ (R : Type u) (S₁ : Type v) [CommSemiring R] (x : S₁),
    MvPolynomial.optionEquivLeft R S₁ (MvPolynomial.X (some x)) = Polynomial.C (MvPolynomial.X x))

end
