/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Remark 7.4.6: bracketing `R[X, Y]` as `R[Y][X]`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 201.





Mathlib already owns both halves of the remark, so this item introduces no new persistent owner:

* `MvPolynomial.sumAlgEquiv R S₁ S₂ : MvPolynomial (S₁ ⊕ S₂) R ≃ₐ[R]
  MvPolynomial S₁ (MvPolynomial S₂ R)` is the `R`-linear identification of `R[X, Y]` with `R[X][Y]`,
  and on generators it sends `X (inl c) ↦ X c`, `X (inr c) ↦ C (X c)`, `C r ↦ C (C r)`. The last two
  laws are exactly the (7.6) reading "a polynomial in `X` whose coefficients are polynomials in
  `Y`". Writing `g` as `Σᵢ (Σⱼ aᵢⱼ Yʲ) Xⁱ` is `MvPolynomial.sumAlgEquiv` applied to `g` (or its
  inverse applied to the bracketed presentation).
* `MvPolynomial.commAlgEquiv R S₁ S₂ : MvPolynomial S₁ (MvPolynomial S₂ R) ≃ₐ[R]
  MvPolynomial S₂ (MvPolynomial S₁ R)` is the canonical algebra isomorphism witnessing that the
  two bracketings are canonically interchangeable, even though they are not syntactically identical.
-/

/- Remark 7.4.6 (1). Main labeled entry. Writing `g` as in (7.6), `g = Σᵢ (Σⱼ aᵢⱼ Yʲ) Xⁱ`, the
natural viewing of `g ∈ R[X, Y]` as an element of `R[Y][X]`, a polynomial in `X` whose coefficients
are polynomials in `Y`, is mathlib's canonical `R`-linear identification
`MvPolynomial.sumAlgEquiv R S₁ S₂ : MvPolynomial (S₁ ⊕ S₂) R ≃ₐ[R] MvPolynomial S₁ (MvPolynomial S₂ R)`.
Its generator law `MvPolynomial.sumAlgEquiv_X_inr` sends `X (inr c)` to `C (X c)`, the source's
"coefficients are polynomials in `Y`". -/
#check @MvPolynomial.sumAlgEquiv
#check @MvPolynomial.sumAlgEquiv_X_inr

/- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 201.



 -/
#check @MvPolynomial.commAlgEquiv
