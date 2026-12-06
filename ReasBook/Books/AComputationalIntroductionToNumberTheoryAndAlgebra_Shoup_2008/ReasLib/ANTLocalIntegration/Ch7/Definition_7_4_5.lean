/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Definition 7.4.5: the multivariate polynomial ring by recursion

Shoup, §7.2.4 "Multi-variate polynomials": "More generally, we can form the ring
`R[X₁, …, Xₙ]` of multi-variate polynomials over `R` in the variables `X₁, …, Xₙ`. Formally, we
can define this ring recursively as `R[X₁, …, Xₙ₋₁][Xₙ]`, that is, the ring of polynomials in the
variable `Xₙ`, with coefficients in `R[X₁, …, Xₙ₋₁]`."

The canonical mathlib owner of `R[X₁, …, Xₙ]` is `MvPolynomial (Fin n) R`, and the recursion is
owned by the shipped algebra isomorphisms into `Polynomial`:

* `MvPolynomial.finSuccEquiv R n : MvPolynomial (Fin (n + 1)) R ≃ₐ[R]
  Polynomial (MvPolynomial (Fin n) R)` is the one-variable step, with index laws
  `finSuccEquiv_X_zero` and `finSuccEquiv_X_succ`;
* `MvPolynomial.optionEquivLeft` is the same step for an arbitrary index type;
* `MvPolynomial.uniqueAlgEquiv` is the base case `R[X₁] = R[X]`.

Following the decision ladder, this definition *identifies* canonical owners, so the main labeled
entry is a labeled `#check` block over these shipped declarations, together with the source-facing
bridge `ofFinSumAlgEquiv`, which writes the ordered index split `Fin m ⊕ Fin n ≃ Fin (m + n)` of
`MvPolynomial.sumAlgEquiv` in the coefficient-then-variables order. All theorem bodies are
`:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- The ordered split of `MvPolynomial.sumAlgEquiv`: the bracketed presentation
`R[X₁, …, Xₘ][Xₘ₊₁, …, Xₘ₊ₙ]` with the coefficient variables drawn from `Fin m` and the outer
variables from `Fin n`. -/
noncomputable abbrev ofFinSumAlgEquiv (R : Type u) (m n : ℕ) [CommSemiring R] :
    MvPolynomial (Fin (m + n)) R ≃ₐ[R] MvPolynomial (Fin m) (MvPolynomial (Fin n) R) :=
  (MvPolynomial.renameEquiv R (finSumFinEquiv.symm)).trans
    (MvPolynomial.sumAlgEquiv R (Fin m) (Fin n))

/-- The pointwise normal form of `ofFinSumAlgEquiv`: it is `MvPolynomial.renameEquiv` along the
inverse ordered index split followed by `MvPolynomial.sumAlgEquiv`. -/
theorem ofFinSumAlgEquiv_apply (R : Type u) (m n : ℕ) [CommSemiring R]
    (f : MvPolynomial (Fin (m + n)) R) :
    ofFinSumAlgEquiv R m n f =
      MvPolynomial.sumAlgEquiv R (Fin m) (Fin n)
        (MvPolynomial.renameEquiv R finSumFinEquiv.symm f) :=
  sorry

/-- Coefficient-variable law: under `ofFinSumAlgEquiv`, the variable `X (Fin.castAdd n i)` with
`i : Fin m` is the variable `X i` of the coefficient ring. -/
theorem ofFinSumAlgEquiv_X_left (R : Type u) (m n : ℕ) [CommSemiring R] (i : Fin m) :
    ofFinSumAlgEquiv R m n (MvPolynomial.X (Fin.castAdd n i)) = MvPolynomial.X i :=
  sorry

/-- Outer-variable law: under `ofFinSumAlgEquiv`, the variable `X (Fin.natAdd m j)` with
`j : Fin n` is the constant polynomial whose coefficient is the variable `X j`. -/
theorem ofFinSumAlgEquiv_X_right (R : Type u) (m n : ℕ) [CommSemiring R] (j : Fin n) :
    ofFinSumAlgEquiv R m n (MvPolynomial.X (Fin.natAdd m j)) =
      MvPolynomial.C (MvPolynomial.X j) :=
  sorry

/-- Scalar law: under `ofFinSumAlgEquiv`, a scalar `r : R` becomes the constant coefficient
`MvPolynomial.C (MvPolynomial.C r)`. -/
theorem ofFinSumAlgEquiv_C (R : Type u) (m n : ℕ) [CommSemiring R] (r : R) :
    ofFinSumAlgEquiv R m n (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) :=
  sorry

end Ch7

/-
Definition 7.4.5. Main labeled entry. The ring `R[X₁, …, Xₙ]` is the canonical mathlib owner
`MvPolynomial (Fin n) R`, and its recursive presentation `R[X₁, …, Xₙ₋₁][Xₙ]` is shipped as an
`AlgEquiv` (with variable laws) rather than as a definitional equality. The ordered split
coefficient-then-variables is `Ch7.ofFinSumAlgEquiv`, with laws `Ch7.ofFinSumAlgEquiv_apply`,
`Ch7.ofFinSumAlgEquiv_X_left`, `Ch7.ofFinSumAlgEquiv_X_right`, `Ch7.ofFinSumAlgEquiv_C`.
-/
#check MvPolynomial
#check MvPolynomial.finSuccEquiv
#check MvPolynomial.finSuccEquiv_X_zero
#check MvPolynomial.finSuccEquiv_X_succ
#check MvPolynomial.optionEquivLeft
#check MvPolynomial.optionEquivLeft_X_none
#check MvPolynomial.optionEquivLeft_X_some
#check MvPolynomial.uniqueAlgEquiv
#check MvPolynomial.sumAlgEquiv
#check MvPolynomial.sumAlgEquiv_X_inl
#check Ch7.ofFinSumAlgEquiv
#check Ch7.ofFinSumAlgEquiv_apply
#check Ch7.ofFinSumAlgEquiv_X_left
#check Ch7.ofFinSumAlgEquiv_X_right
#check Ch7.ofFinSumAlgEquiv_C

end
