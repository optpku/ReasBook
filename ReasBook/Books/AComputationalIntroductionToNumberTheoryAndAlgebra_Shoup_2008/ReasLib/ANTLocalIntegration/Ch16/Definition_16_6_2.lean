/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Definition 16.6.2: the field of rational functions in `n` variables

Let `F` be a field. Applying the field-of-fractions construction of Definition 16.6.1 to the
multivariate polynomial ring `F[X₁,…,Xₙ]` yields a field denoted `F(X₁,…,Xₙ)`, the field of
rational functions over `F` in the variables `X₁,…,Xₙ`.

In mathlib the multivariate polynomial ring is `MvPolynomial (Fin n) F`, with the source
variables corresponding to `MvPolynomial.X i`, and its field of fractions is
`FractionRing (MvPolynomial (Fin n) F)`, which carries the canonical instances
`Field` and `IsFractionRing (MvPolynomial (Fin n) F) _`. For `n = 1` the univariate
owner of Definition 16.6.1, `RatFunc F`, is the corresponding presentation.
-/

public section

open MvPolynomial

variable (F : Type u) [Field F] (n : ℕ)

/-- Definition 16.6.2: for a field `F`, the field of fractions of the multivariate
polynomial ring `F[X₁,…,Xₙ]`, i.e. of `MvPolynomial (Fin n) F`, is
`FractionRing (MvPolynomial (Fin n) F)`; it is denoted `F(X₁,…,Xₙ)` and called the field of
rational functions over `F` in the variables `X₁,…,Xₙ`. For `n = 1` the univariate owner of
Definition 16.6.1, `RatFunc F`, is the corresponding presentation. -/
abbrev multivariateFractionRing : Type u := FractionRing (MvPolynomial (Fin n) F)

namespace multivariateFractionRing

variable {F} {n}

/-- The fraction of the polynomials `p` and `q` with `q ≠ 0` is an element of the field of
rational functions `F(X₁,…,Xₙ)`. -/
noncomputable def ofFrac (p q : MvPolynomial (Fin n) F) (hq : q ≠ 0) :
    multivariateFractionRing F n :=
  IsLocalization.mk' (FractionRing (MvPolynomial (Fin n) F)) p
    ⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩

/-- Companion normal form: the fraction of `p` by the nonzero polynomial `q` in `F(X₁,…,Xₙ)`
is the quotient of the images of `p` and `q` under `algebraMap` into the fraction field, i.e.
`ofFrac p q hq = algebraMap p / algebraMap q`. -/
theorem ofFrac_eq_div (p q : MvPolynomial (Fin n) F) (hq : q ≠ 0) :
    ofFrac p q hq = algebraMap (MvPolynomial (Fin n) F) (multivariateFractionRing F n) p /
      algebraMap (MvPolynomial (Fin n) F) (multivariateFractionRing F n) q := sorry

/-- Companion: the `i`-th variable `Xᵢ` of `F(X₁,…,Xₙ)` is the fraction of
`MvPolynomial.X i` by `1`. -/
theorem ofFrac_X (i : Fin n) :
    ofFrac (MvPolynomial.X i) 1 one_ne_zero =
      algebraMap (MvPolynomial (Fin n) F) (multivariateFractionRing F n) (MvPolynomial.X i) := sorry

/-- Every element of `F(X₁,…,Xₙ)` is the fraction of polynomials in `X₁,…,Xₙ` by a nonzero
polynomial. -/
theorem exists_ofFrac_eq (z : multivariateFractionRing F n) :
    ∃ (p q : MvPolynomial (Fin n) F) (hq : q ≠ 0), ofFrac p q hq = z := sorry

end multivariateFractionRing

end

public section

variable (F : Type u) [Field F] (n : ℕ)

#check FractionRing (MvPolynomial (Fin n) F)
#check (inferInstance : Field (FractionRing (MvPolynomial (Fin n) F)))
#check (inferInstance :
  IsFractionRing (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)))
#check (fun i : Fin n ↦ MvPolynomial.X i : Fin n → MvPolynomial (Fin n) F)
#check (fun (i : Fin n) (a : F) ↦ MvPolynomial.C a * MvPolynomial.X i)

end
