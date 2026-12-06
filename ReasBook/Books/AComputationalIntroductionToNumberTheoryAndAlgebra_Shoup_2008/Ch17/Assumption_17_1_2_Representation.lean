/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Assumption_17_1_2_CoeffVector
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

open Polynomial Finset

/-!
# Representation of a polynomial by its coefficient vector (source §17.1, Assumption 17.1.2)

Shoup, §17.1, assumes that `g = ∑_{i = 0}^{k−1} aᵢ Xⁱ ∈ R[X]` is represented as the
coefficient vector `(a₀, a₁, …, a_{k−1})`, and that when `g` is non-zero the last
coefficient `a_{k−1}` is non-zero.

This module states the source's two clauses in terms of the canonical data `polyCoeffs` and
`coeffPanel` (`Ch17.Assumption_17_1_2_CoeffVector`), under Shoup's length hypothesis
`polyLen g ≤ k` (`Ch17.Remark_17_1_2_PolyLen`): the padded vector `coeffPanel g k` is exactly the
displayed tuple, marks the positions of vanishing trailing coefficients, and reconstructs `g`;
in the non-zero case the last entry of the truncated vector is the non-zero leading coefficient.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [Semiring R]

/-- The coefficient vector of `g` is mathlib's coefficient list in the opposite order: mathlib lists
the leading coefficient first and the constant coefficient last, while the source's
vector `(a₀, …, a_{k−1})` is constant coefficient first. -/
theorem polyCoeffs_reverse_coeffList (g : R[X]) : polyCoeffs g = g.coeffList.reverse :=
  sorry

/-- The zero polynomial has the empty coefficient vector. -/
theorem polyCoeffs_zero : polyCoeffs (0 : R[X]) = [] :=
  sorry

/-- Compatibility of the two vector lengths: when the support fits in `k` entries
(`polyLen g ≤ k`), the truncated coefficient vector has at most `k` entries and the padded vector
`coeffPanel g k` has exactly `k`. -/
theorem polyCoeffs_length_of_polyLen_le [DecidableEq R] (g : R[X]) (k : ℕ)
    (hg : polyLen g ≤ k) :
    (polyCoeffs g).length ≤ k ∧ (coeffPanel g k).length = k :=
  sorry

/-- For non-zero `g`, the coefficient vector has exactly `deg(g) + 1` entries — it stops at the
leading coefficient, with no trailing zeros. -/
theorem polyCoeffs_length_of_ne_zero (g : R[X]) (hg : g ≠ 0) :
    (polyCoeffs g).length = g.natDegree + 1 :=
  sorry

/-- The last entry of the coefficient vector of non-zero `g` is the non-zero leading
coefficient: this is the source's condition that `a_{k−1}` is non-zero when `g` is non-zero,
stated at the canonical last index. This holds over any semiring. -/
theorem polyCoeffs_last_of_ne_zero (g : R[X]) (hg : g ≠ 0) :
    (polyCoeffs g).getLast? = some g.leadingCoeff ∧ g.leadingCoeff ≠ 0 :=
  sorry

/-- Reconstruction: the coefficient vector of `g` is a low-to-high list of the coefficients of `g`,
so the polynomial it lists is `g` itself. -/
theorem polyCoeffs_toPolynomial (g : R[X]) :
    g = (polyCoeffs g).foldr (fun c q ↦ C c + X * q) 0 :=
  sorry

/-- The source's displayed form with a fixed number `k` of coefficients:
`g = ∑_{i = 0}^{k−1} aᵢ Xⁱ` with `aᵢ = g.coeff i`, i.e. the padded vector
`coeffPanel g k` reconstructs `g` when the support fits in `k` entries. -/
theorem coeffPanel_toPolynomial [DecidableEq R] (g : R[X]) (k : ℕ) (hk : polyLen g ≤ k) :
    g = ∑ i ∈ range k, C (g.coeff i) * X ^ i :=
  sorry

/-- The padding form of the representative: for computational purposes
`g = ∑_{i = 0}^{k−1} aᵢ Xⁱ ∈ R[X]` is represented as the coefficient vector
`(a₀, a₁, …, a_{k−1})`. With `aᵢ = g.coeff i` and
`a = coeffPanel g k` (so `a` has length `k`), the source's displayed tuple has no vanishing
trailing coefficients precisely when `a` is obtained by padding the truncated coefficient vector
`polyCoeffs g` with zeros up to length `k`.

(The difference between the source's `(a₀, …, a_{k−1})` and the canonical truncated vector is
exactly trailing zeros; when `g` is non-zero there are none,
see `coeffPanel_last_of_ne_zero`.) -/
theorem panel_eq_padded_polyCoeffs [DecidableEq R] (g : R[X]) (k : ℕ) (hk : polyLen g ≤ k) :
    ((coeffPanel g k).length = k ∧ ∀ i : ℕ, ∀ hi : i < k,
        (coeffPanel g k)[i]'((coeffPanel_length g k).symm ▸ hi) = g.coeff i) ↔
      coeffPanel g k = polyCoeffs g ++ List.replicate (k - (polyCoeffs g).length) 0 :=
  sorry

/-- The non-zero form of the representative at the length of the representation: when `g` is
non-zero and `k = polyLen g` (no spare trailing entries), the padded tuple ends in the non-zero
leading coefficient, i.e. its last entry is the source's `a_{k−1} ≠ 0`. -/
theorem coeffPanel_last_of_ne_zero [DecidableEq R] (g : R[X]) (k : ℕ) (hg : g ≠ 0)
    (hk : k = polyLen g) :
    (coeffPanel g k).getLast? = some g.leadingCoeff ∧ g.leadingCoeff ≠ 0 :=
  sorry

/-- The no-trailing-zero form of the representative, valid for every size `k` with
`polyLen g ≤ k`: when `g` is non-zero, every tuple entry beyond the leading coefficient is `0`,
so `a_{k−1} = 0` in the padded tuple unless the representation has no spare entries. -/
theorem coeffPanel_eq_zero_of_leading_lt [DecidableEq R] (g : R[X]) (k : ℕ) (hg : g ≠ 0)
    (hk : polyLen g ≤ k) (i : ℕ) (hgi : g.natDegree < i) (hik : i < k) :
    (coeffPanel g k)[i]'((coeffPanel_length g k).symm ▸ hik) = 0 :=
  sorry

end PolyQuotient

end
