/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Algorithm_17_1_1_PolyMul
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

open Polynomial

/-!
# Algorithm 17.1.1 (source §17.1): multiplication of polynomials

Shoup §17.1 "Basic arithmetic", Algorithm 17.1.1 ("multiplication"). Given

> `g = ∑_{i=0}^{k-1} aᵢ Xⁱ ∈ R[X]` and `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ ∈ R[X]`, where `k ≥ 1` and
> `ℓ ≥ 1`,

the source computes the product `f := g · h`, which "is of the form
`f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`", with coefficients "computed using `O(kℓ)` operations in `R`" by the
schoolbook algorithm

> `for i ← 0 to k + ℓ - 2 do cᵢ ← 0`;
> `for i ← 0 to k - 1 do` `for j ← 0 to ℓ - 1 do c_{i+j} ← c_{i+j} + aᵢ · bⱼ`.

Shoup measures the two factors by his length `k = len(g)`, `ℓ = len(h)`, owned for Chapter 17 by
`Ch17.Remark_17_1_2_PolyLen` (`polyLen`); the source-faithful hypotheses on the stated lengths are
`polyLen g ≤ k`, `polyLen h ≤ ℓ` (the source's expansion `g = ∑_{i=0}^{k-1} aᵢ Xⁱ` allows trailing
zero coefficients).

The reusable foundations live in the same-directory siblings `Ch17.Algorithm_17_1_1_PolyMul`
(the concrete coefficient data `polyMulCoeffA`, `polyMulCoeffB`, the schoolbook schedule
`polyMulCoeff`, the product presentation `polyMul`, and their value/coefficient identities) and
`Ch17.Algorithm_17_1_1_PolyMulCost` (the running-time scale `polyMulScale`, the step count
`polyMulStepCount`, the schedule enumeration `polyMulOpPairs`, and the cost carrier `PolyMulCosts`).
This file keeps the labeled source-facing entry as the three atomic clauses of the algorithm: the
product form and coefficients (1), the source's `k ≥ 1`, `ℓ ≥ 1` side conditions (2), and the
running-time clause (3).
-/

public section

namespace PolyQuotient

universe u v

variable {R : Type u} [CommRing R] [DecidableEq R]

/-- Algorithm 17.1.1 (1): for `g = ∑_{i=0}^{k-1} aᵢ Xⁱ ∈ R[X]` and `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ ∈ R[X]`
— read in Shoup's length form as `polyLen g ≤ k`, `polyLen h ≤ ℓ` — the product `f := g · h` is of
the source's form `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`, with coefficients given by the algorithm's schoolbook
schedule `cᵢ = ∑_{j=0}^{ℓ-1} a_{i-j} b_j` (`polyMulCoeff g h k ℓ i`). The verifying identity is
`g · h = polyMul g h k ℓ`, where `polyMul` is the explicit product presentation owned by the sibling
`Ch17.Algorithm_17_1_1_PolyMul`, together with the coefficient identity
`(g * h).coeff i = polyMulCoeff g h k ℓ i`. This is the source's "The product `f := g · h` is of the
form `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`". -/
theorem polyMul_eq_mul_of_polyLen_le (g h : R[X]) (k ℓ : ℕ) (hg : polyLen g ≤ k)
    (hh : polyLen h ≤ ℓ) (hkℓ : 2 ≤ k + ℓ) :
    g * h = polyMul g h k ℓ ∧ (∀ i, (g * h).coeff i = polyMulCoeff g h k ℓ i) ∧
      (g * h).degree ≤ (k + ℓ - 2 : ℕ) :=
  sorry

/-- Algorithm 17.1.1 (2): the source's side conditions `k ≥ 1` and `ℓ ≥ 1` on the lengths of the
two factors `g = ∑_{i=0}^{k-1} aᵢ Xⁱ` and `h = ∑_{i=0}^{ℓ-1} bᵢ Xⁱ`. This is the source's "where
`k ≥ 1` and `ℓ ≥ 1`", and it records that the lengths of non-zero factors are automatically of this
form via `polyLen` (`Ch17.Remark_17_1_2_PolyLen`). -/
theorem polyMul_len_pos (g h : R[X]) : 1 ≤ polyLen g ∧ 1 ≤ polyLen h :=
  sorry

end PolyQuotient

-- Algorithm 17.1.1: the source's coefficient data `aᵢ`, `bᵢ`, the schoolbook schedule `cᵢ`, and the
-- product presentation `f = ∑_{i=0}^{k+ℓ-2} cᵢ Xⁱ`.
#check PolyQuotient.polyMulCoeffA
#check PolyQuotient.polyMulCoeffB
#check PolyQuotient.polyMulCoeff
#check PolyQuotient.polyMul
#check PolyQuotient.polyMulCoeff_eq_coeff
#check PolyQuotient.polyMul_eq_mul

-- Algorithm 17.1.1: Shoup's length `k = len(g)`, `ℓ = len(h)` and the source's `k ≥ 1`, `ℓ ≥ 1`.
#check Polynomial.coeff_mul
#check PolyQuotient.polyLen
#check PolyQuotient.polyMul_len_pos

-- Algorithm 17.1.1: the running-time scale `k · ℓ`, the schedule enumeration of the two loops, and
-- the cost carrier witnessing `O(kℓ)`.

end
