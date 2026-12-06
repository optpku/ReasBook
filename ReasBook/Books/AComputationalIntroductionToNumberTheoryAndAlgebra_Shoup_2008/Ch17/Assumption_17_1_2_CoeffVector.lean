/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Degree.Defs

open Polynomial

/-!
# Coefficient vectors of polynomials (source §17.1, Assumption 17.1.2)

Shoup, §17.1, assumes that a polynomial `g = ∑_{i = 0}^{k−1} aᵢ Xⁱ ∈ R[X]` is represented
for computation by its coefficient vector `(a₀, a₁, …, a_{k−1})`: constant coefficient
first, leading coefficient last, with no trailing zeros when `g ≠ 0`.

This module owns the concrete data of that representation: `polyCoeffs g : List R`, the
low-to-high coefficient vector of `g` truncated at its support, and `coeffPanel g k`, the padded
`k`-entry form `(a₀, …, a_{k−1})` with `aᵢ = g.coeff i`. Both are plain lists
computed from `g`;
the no-trailing-zero condition is a theorem (see `Assumption_17_1_2_Representation`), not a field.
Mathlib's `Polynomial.coeffList` is the same data in the opposite order
(`polyCoeffs g = g.coeffList.reverse`).
-/

@[expose] public section

namespace PolyQuotient

universe u

variable {R : Type u} [Semiring R]

/-- Number of dense coefficients, including the single zero entry for the
computational representation of the zero polynomial. -/
noncomputable def tractablePolyLen (g : R[X]) : ℕ := g.natDegree + 1

theorem tractablePolyLen_def (g : R[X]) :
    tractablePolyLen g = g.natDegree + 1 := rfl

/-- Unpadded coefficients in increasing order. The empty vector is reserved
for zero in this unpadded list; padding can add a single zero when needed. -/
def polyCoeffs (g : R[X]) : List R := g.coeffList.reverse

theorem polyCoeffs_def (g : R[X]) :
    polyCoeffs g = g.coeffList.reverse := rfl

theorem polyCoeffs_length (g : R[X]) (hg : g ≠ 0) :
    (polyCoeffs g).length = g.natDegree + 1 := by sorry

theorem polyCoeffs_coeff (g : R[X]) (i : ℕ) (hi : i < (polyCoeffs g).length) :
    (polyCoeffs g)[i]'hi = g.coeff i := by sorry

theorem polyCoeffs_eq_nil_iff (g : R[X]) : polyCoeffs g = [] ↔ g = 0 := by sorry

theorem polyCoeffs_getLast?_of_ne_zero (g : R[X]) (hg : g ≠ 0) :
    (polyCoeffs g).getLast? = some g.leadingCoeff := by sorry

/-- Exactly k coefficients, in increasing degree order. -/
def coeffPanel (g : R[X]) (k : ℕ) : List R :=
  (List.range k).map fun i ↦ g.coeff i

theorem coeffPanel_length (g : R[X]) (k : ℕ) : (coeffPanel g k).length = k := by sorry

theorem coeffPanel_def (g : R[X]) (k : ℕ) (i : ℕ) (hi : i < k) :
    (coeffPanel g k)[i]'((coeffPanel_length g k).symm ▸ hi) = g.coeff i := by sorry

theorem coeffPanel_eq_polyCoeffs_append_replicate (g : R[X]) (k : ℕ)
    (hlen : (polyCoeffs g).length ≤ k) :
    coeffPanel g k = polyCoeffs g ++ List.replicate (k - (polyCoeffs g).length) 0 := by sorry

end PolyQuotient

end
