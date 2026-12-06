/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

open Polynomial Finset

/-!
# Polynomial multiplication (source §17.1, Algorithm 17.1.1)

Reusable foundation for `Ch17/Algorithm_17_1_1.lean` (source §17.1 "Basic arithmetic",
Algorithm 17.1.1 "multiplication"). Writing

> `g = ∑_{i=0}^{k-1} aᵢ Xⁱ ∈ R[X]` and `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ ∈ R[X]` with `k ≥ 1`, `ℓ ≥ 1`,

the source computes the product `f := g · h`. This module owns the source-faithful surface of the
multiplication algorithm: the explicit coefficient data `aᵢ = g.coeff i`, `bᵢ = h.coeff i` of the
two factors, the source's product presentation `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`, the explicit schoolbook
coefficient schedule `cᵢ = ∑_{j=0}^{ℓ-1} a_{i-j} b_j` of the algorithm's nested loops
`for i ← 0 to k + ℓ - 2 do cᵢ ← 0`, `for i ← 0 to k - 1 do for j ← 0 to ℓ - 1 do c_{i+j} ← c_{i+j} + aᵢ · bⱼ`,
and the identity that this schedule recovers the product.

The source measures the two polynomials by Shoup's length `k = len(g)`, `ℓ = len(h)`
(`Ch17.Remark_17_1_2_PolyLen`, `polyLen`). The source-faithful hypotheses on the two lengths are
therefore `polyLen g ≤ k` and `polyLen h ≤ ℓ` — the factors are supported in degrees `< k` and `< ℓ`,
which is exactly the source's `g = ∑_{i=0}^{k-1} aᵢ Xⁱ` with the convention that trailing
coefficients may be zero. Under these hypotheses the schoolbook schedule has the source's
degree bound `deg(f) ≤ k + ℓ - 2` and its value identity `g · h = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`.

Everything here is stated over an arbitrary `CommRing R`; `k`, `ℓ` are the source's `len(g)`,
`len(h)` rather than computed in the statements, so the hypotheses can always be discharged by
`k := polyLen g`, `ℓ := polyLen h`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [CommRing R] [DecidableEq R]

/-- The source's coefficient sequence `aᵢ = g.coeff i` (`i = 0, …, k - 1`) of the first factor
`g = ∑_{i=0}^{k-1} aᵢ Xⁱ` of Algorithm 17.1.1. This is the explicit `R[X]`-coefficient datum the
algorithm's inner update `c_{i+j} ← c_{i+j} + aᵢ · bⱼ` consumes. -/
def polyMulCoeffA (g : R[X]) (k i : ℕ) : R :=
  if i < k then g.coeff i else 0

/-- The source's coefficient sequence `bᵢ = h.coeff i` (`i = 0, …, ℓ - 1`) of the second factor
`h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ` of Algorithm 17.1.1. This is the explicit `R[X]`-coefficient datum the
algorithm's inner update `c_{i+j} ← c_{i+j} + aᵢ · bⱼ` consumes. -/
def polyMulCoeffB (h : R[X]) (ℓ i : ℕ) : R :=
  if i < ℓ then h.coeff i else 0

/-- The explicit coefficient schedule `cᵢ = ∑_{j=0}^{ℓ-1} a_{i-j} b_j` of Algorithm 17.1.1: the
`i`-th coefficient of the product is accumulated by the inner loop
`for i ← 0 to k - 1 do for j ← 0 to ℓ - 1 do c_{i+j} ← c_{i+j} + aᵢ · bⱼ`, each pair `(i, j)`
contributing `aᵢ · bⱼ` to the coefficient of index `i + j`. Reading the loop in the product's index
`i` and solving `i + j = i` for the inner index `j = i - i'` gives the displayed sum, which is the
schoolbook convolution schedule. This is genuine `R`-valued data, not a proof obligation, and it is
the source's `cᵢ`. -/
def polyMulCoeff (g h : R[X]) (k ℓ i : ℕ) : R :=
  ∑ j ∈ range ℓ, polyMulCoeffA g k (i - j) * polyMulCoeffB h ℓ j

/-- The source's product presentation `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ` of Algorithm 17.1.1: the
polynomial whose `i`-th coefficient is the schoolbook schedule `cᵢ = polyMulCoeff g h k ℓ i` for
`i ≤ k + ℓ - 2` (and `0` beyond). This is the sink `f := g · h` in the source's stated form, and
`polyMulCoeff`/`polyMul` are explicit `R`-valued data. -/
noncomputable def polyMul (g h : R[X]) (k ℓ : ℕ) : R[X] :=
  ∑ i ∈ range (k + ℓ - 1), C (polyMulCoeff g h k ℓ i) * X ^ i

/-- The algorithm exhibits the product in the source's form: for `g, h ∈ R[X]` supported in degrees
`< k`, `< ℓ` (the source's `g = ∑_{i=0}^{k-1} aᵢ Xⁱ`, `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ`, in Shoup's length
form `polyLen g ≤ k`, `polyLen h ≤ ℓ`), the factor `g` equals its stated expansion
`∑_{i=0}^{k-1} aᵢ Xⁱ` in the coefficient data `aᵢ = polyMulCoeffA g k i`. This is the "let `g` be
`∑_{i=0}^{k-1} aᵢ Xⁱ`" clause of the source. -/
theorem polyMul_expand_left (g : R[X]) (k : ℕ) (hg : polyLen g ≤ k) :
    g = ∑ i ∈ range k, C (polyMulCoeffA g k i) * X ^ i :=
  sorry

/-- The algorithm exhibits the product in the source's form: for `g, h ∈ R[X]` supported in degrees
`< k`, `< ℓ`, the factor `h` equals its stated expansion `∑_{i=0}^{ℓ-1} bᵢ Xⁱ` in the coefficient
data `bᵢ = polyMulCoeffB h ℓ i`. This is the "let `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ`" clause of the source. -/
theorem polyMul_expand_right (h : R[X]) (ℓ : ℕ) (hh : polyLen h ≤ ℓ) :
    h = ∑ i ∈ range ℓ, C (polyMulCoeffB h ℓ i) * X ^ i :=
  sorry

/-- Defining equation of the schoolbook schedule: `polyMulCoeff g h k ℓ i` is the source's
`cᵢ = ∑_{j=0}^{ℓ-1} a_{i-j} b_j`, the coefficient the inner loop accumulates at output index `i`.
This is the normal form downstream coefficient claims rewrite with. -/
theorem polyMulCoeff_def (g h : R[X]) (k ℓ i : ℕ) :
    polyMulCoeff g h k ℓ i = ∑ j ∈ range ℓ, polyMulCoeffA g k (i - j) * polyMulCoeffB h ℓ j :=
  sorry

/-- Clause (1) of the source's product description: with `k = len(g)`, `ℓ = len(h)` the coefficients
of `f = g · h` are the schoolbook schedule, `f.coeff i = cᵢ = ∑_{j=0}^{ℓ-1} a_{i-j} b_j`. This is
the source's "the coefficients of which can be computed using `O(kℓ)` operations in `R`", read as the
identity of the computed coefficients with the product's coefficients. -/
theorem polyMulCoeff_eq_coeff (g h : R[X]) (k ℓ i : ℕ) (hg : polyLen g ≤ k) (hh : polyLen h ≤ ℓ) :
    (g * h).coeff i = polyMulCoeff g h k ℓ i :=
  sorry

/-- Clause (1) of the source's product description: the schoolbook schedule vanishes beyond the
source's last index `k + ℓ - 2`, i.e. `cᵢ = 0` for `i ≥ k + ℓ - 1`. This is the source's "`f` is of
the form `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`". -/
theorem polyMulCoeff_eq_zero_of_le (g h : R[X]) (k ℓ i : ℕ) (hi : k + ℓ - 1 ≤ i) :
    polyMulCoeff g h k ℓ i = 0 :=
  sorry

/-- Clause (1) of the source's product description: for `g, h ∈ R[X]` supported in degrees `< k`,
`< ℓ`, the product is the source's presentation `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ` in the schoolbook
coefficient schedule, `g · h = polyMul g h k ℓ`. This is the source's "The product
`f := g · h` is of the form `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`", with the coefficients `cᵢ` computed by the
algorithm's two loops. -/
theorem polyMul_eq_mul (g h : R[X]) (k ℓ : ℕ) (hg : polyLen g ≤ k) (hh : polyLen h ≤ ℓ) :
    polyMul g h k ℓ = g * h :=
  sorry

/-- Clause (2) of the source's product description: the degree of the product is at most the
source's last index `k + ℓ - 2`, i.e. `deg(g · h) ≤ k + ℓ - 2` whenever `k + ℓ ≥ 2` — the source's
"`f` is of the form `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`" read as the vanishing of all coefficients above the
displayed range. -/
theorem polyMul_degree_le (g h : R[X]) (k ℓ : ℕ) (hg : polyLen g ≤ k) (hh : polyLen h ≤ ℓ)
    (hkℓ : 2 ≤ k + ℓ) :
    (g * h).degree ≤ (k + ℓ - 2 : ℕ) :=
  sorry

end PolyQuotient

-- Canonical anchors for this multiplication surface: Shoup's `len` of polynomials and mathlib's
-- product.
#check PolyQuotient.polyLen
#check Polynomial.coeff_mul
#check PolyQuotient.polyMulCoeffA
#check PolyQuotient.polyMulCoeffB
#check PolyQuotient.polyMulCoeff
#check PolyQuotient.polyMul
#check PolyQuotient.polyMulCoeff_eq_coeff
#check PolyQuotient.polyMul_eq_mul

end
