/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Assumption_17_1_2_CoeffVector
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Assumption_17_1_2_Representation
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Assumption 17.1.2 (source §17.1 "Basic arithmetic"): coefficient-vector representation

Shoup, §17.1, assumes for computational purposes that a polynomial
`g = ∑_{i = 0}^{k−1} aᵢ Xⁱ ∈ R[X]` is represented as the coefficient vector
`(a₀, a₁, …, a_{k−1})`, and that when `g` is non-zero the coefficient `a_{k−1}` is
non-zero.

The concrete data lives in `Ch17.Assumption_17_1_2_CoeffVector` (`polyCoeffs`, the truncated
low-to-high coefficient vector, and `coeffPanel`, its padded `k`-entry form) and the source's two
clauses, together with the bridges to `Polynomial.coeffList` and Shoup's `polyLen`, are stated in
`Ch17.Assumption_17_1_2_Representation`. The source's closing prose about the addition,
subtraction, multiplication and division algorithms (and the remark that leading-zero stripping is
not discussed) introduces no further datum here; those algorithms are Algorithm 17.1.1 and
Remark 17.1.1, whose API consumes these coefficient vectors.
-/

public section

open Polynomial Finset

namespace PolyQuotient

universe u

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- Assumption 17.1.2 (1): for computational purposes a polynomial
`g = ∑_{i = 0}^{k−1} aᵢ Xⁱ ∈ R[X]` is represented by its coefficient vector
`(a₀, a₁, …, a_{k−1})` with `aᵢ = g.coeff i`; with `k = tractablePolyLen g = deg(g) + 1`
the vector is `polyCoeffs g` (`Ch17.Assumption_17_1_2_CoeffVector`), and the display
reconstructs `g`. This holds also for `g = 0`, where the convention gives `k = 1` and
`a₀ = 0`. -/
theorem assumption_17_1_2_coefficient_vector (g : R[X]) :
    g = ∑ i ∈ range (tractablePolyLen g), C (g.coeff i) * X ^ i :=
  sorry

/-- Assumption 17.1.2 (2): when `g` is non-zero, the last coefficient `a_{k−1}` of its
representation as the `k`-tuple `(a₀, a₁, …, a_{k−1})` at the source length `k = polyLen g`
is non-zero. There `k − 1 = g.natDegree`, so the last entry is the leading coefficient
`g.leadingCoeff = g.coeff g.natDegree`. The no-zero-divisors hypothesis is needed: over a ring
with zero divisors such as `ZMod 4`, the non-zero polynomial `2X` has zero leading coefficient.
The condition is vacuous for `g = 0`, whose representation is the one-tuple `(0)`. -/
theorem assumption_17_1_2_nonzero_last_coeff [DecidableEq R] (g : R[X]) (k : ℕ) (hg : g ≠ 0)
    (hk : k = polyLen g) :
    g.coeff (k - 1) ≠ 0 :=
  sorry

end PolyQuotient

end
