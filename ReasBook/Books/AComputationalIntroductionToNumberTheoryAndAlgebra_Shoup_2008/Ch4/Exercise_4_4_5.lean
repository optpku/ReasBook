/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_4_1_Residue
public import Mathlib.Data.List.OfFn

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_1_Bound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2_SmallPrimes
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_3

/-!
# Exercise 4.4.5 (source Exercise 4.17, §4.4): multiplying polynomials with large integer
coefficients

The source (Shoup, §4.4 "Speeding up algorithms via modular computation", Exercise 4.17) asks the
reader to apply the section's modular-computation ideas to multiplying two polynomials whose
coefficients are large integers: first determine the running time of the "obvious" algorithm for
multiplying two such polynomials, and then design and analyze a "modular" algorithm.

## Mathematics

Let `A = ∑_{i = 0}^{m - 1} aᵢ X ^ i` and `B = ∑_{j = 0}^{m - 1} bⱼ X ^ j` be polynomials with `m`
integer coefficients, each of bit length at most `ℓ`. Their product `C := A * B` has coefficients

`c_k = ∑_{i + j = k} aᵢ bⱼ`  (the source's coefficient rule),

which is literally the canonical mathlib identity `Polynomial.coeff_mul` read on
`Finset.antidiagonal k`. The "obvious" schoolbook algorithm forms every one of the `m ^ 2`
products `aᵢ bⱼ` and accumulates them into `c_k`; each product is a multiplication of two integers
of bit length `ℓ`, costing `O (ℓ ^ 2)`, and the `m ^ 2` accumulations each cost `O (ℓ)`, giving
the running time

`O (m ^ 2 * ℓ ^ 2)`  (part (a) of the exercise).

The "modular" algorithm reduces the coefficients modulo a pre-computed family of small primes
`n₁, …, n_k` (the data owner of Assumption 4.4.2, `Ch4.SmallPrimeFamily`), performs the polynomial
product modulo each `nᵢ` (constant time per coefficient arithmetic step), and reconstructs the true
integer coefficients from their residues by the Chinese remainder theorem with *balanced*
remainders; correctness is exactly the balanced-representative recovery of §4.4. Concretely: `k`
is chosen so that the modulus `n := ∏ᵢ nᵢ` exceeds `2 * M'` (the standing bound of Assumption
4.4.1), and since the coefficients of `A`, `B` have bit length at most `ℓ` this needs `k` of order
`ℓ`; the reductions of the `~ 2 * m` coefficients of `A` and `B` modulo the `k = O (ℓ)`
word-sized primes cost `O (ℓ)` each, hence `O (m * ℓ ^ 2)` in total, the `m ^ 2` coefficient
products modulo each prime cost `O (ℓ)` for the `k = O (ℓ)` primes, hence `O (m ^ 2 * ℓ)` (constant
time per modular arithmetic step), and the CRT reconstruction of `~ 2 * m` coefficients costs
`O (m * ℓ ^ 2)`, so the running time becomes

`O (m * ℓ ^ 2 + m ^ 2 * ℓ)`  (part (b) of the exercise).

## What this file owns

The coefficient rule and the cost estimates are the source's deliverables; the algebraic content of
the coefficient rule already has the canonical owner `Polynomial.coeff_mul`, so no new algebraic
owner is introduced. The genuinely new surface is atomic and source-facing:

* `Exercise 4.4.5 (1)` — the coefficient rule `c_k = ∑_{i + j = k} aᵢ bⱼ` on `Polynomial ℤ`.
* `Exercise 4.4.5 (2)` — the concrete right-hand side `polyMulNaiveBound m ℓ = m ^ 2 * ℓ ^ 2` and
  the part-(a) running-time bound for any algorithm whose operation count it dominates.
* `Exercise 4.4.5 (3)` — the concrete right-hand side
  `polyMulModularBound m ℓ = m * ℓ ^ 2 + m ^ 2 * ℓ` and the part-(b) running-time bound
  `O (m * ℓ ^ 2 + m ^ 2 * ℓ)`.
* `Exercise 4.4.5 (4)` — the coefficient-level balanced-reconstruction bridge that makes the
  modular algorithm correct: a balanced residue modulo `n` recovers the true integer coefficient
  `(A * B).coeff k` of the product, via `Matrix.eq_of_modEq_of_balanced` of `Ch4.Exercise_4_4_3`.

The size parameters `m` (number of coefficients) and `ℓ` (coefficient bit length) are explicit, and
the two concrete `ℕ`-valued bounds are data (never `sorry`); only the two `IsBigO` comparisons and
the recovery bridge are `Prop`-valued and deferred with `:= sorry`.

Statements only: every proof body is `:= sorry`.
-/

open Filter Asymptotics

open scoped Topology

@[expose] public section

namespace Polynomial

/-- Exercise 4.4.5 (1) [source Exercise 4.17, the coefficient rule]: the coefficient of `X ^ k` in
the product `A * B` of two integer polynomials is the source's sum `c_k = ∑_{i + j = k} aᵢ bⱼ`,
written as the canonical `Finset.antidiagonal` sum over the pairs of indices whose exponents add to
`k`. This is the source-facing specialization of the canonical general identity
`Polynomial.coeff_mul` to the source's large-integer coefficients, which is the algebraic
ingredient of both the "obvious" and the "modular" algorithm. -/
theorem coeff_mul_int (A B : Polynomial ℤ) (k : ℕ) :
    (A * B).coeff k = ∑ x ∈ Finset.antidiagonal k, A.coeff x.1 * B.coeff x.2 :=
  sorry

/-- Bridge from the product coefficient rule back to the range form `c_k = ∑_{i = 0}^{k} aᵢ b_{k-i}`
in which the source writes the sum `∑_{i + j = k} aᵢ bⱼ`: the antidiagonal sum over the pairs
`(i, j)` with `i + j = k` equals the range sum over `i ∈ {0, …, k}` with `j := k - i`. This is the
`Finset.Nat.sum_antidiagonal_eq_sum_range_succ` transport used when a later item needs the explicit
`aᵢ b_{k-i}` reading. -/
theorem coeff_mul_int_eq_sum_range (A B : Polynomial ℤ) (k : ℕ) :
    (A * B).coeff k = ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) :=
  sorry

end Polynomial

namespace Ch4

/-- The explicit right-hand side of the "obvious" (schoolbook) polynomial-multiplication running
time of Exercise 4.4.5: for two polynomials with `m` coefficients each of bit length at most `ℓ`,
the `m ^ 2` products `aᵢ bⱼ` cost `O (ℓ ^ 2)` each and the `m ^ 2` accumulations cost `O (ℓ)`
each, giving the `ℕ`-valued estimate `m ^ 2 * ℓ ^ 2` (the `ℓ ^ 2` term dominating). This is
deterministic data, usable without any cost oracle. -/
def polyMulNaiveBound (m ℓ : ℕ) : ℕ :=
  m ^ 2 * ℓ ^ 2

/-- Defining equation of the naive cost bound: `polyMulNaiveBound m ℓ = m ^ 2 * ℓ ^ 2`, the
source's `O (m ^ 2 * ℓ ^ 2)` right-hand side written explicitly. -/
theorem polyMulNaiveBound_eq (m ℓ : ℕ) : polyMulNaiveBound m ℓ = m ^ 2 * ℓ ^ 2 :=
  rfl

/-- The explicit right-hand side of the "modular" polynomial-multiplication running time of
Exercise 4.4.5: reducing the `~ 2 * m` coefficients of `A` and `B` modulo the `k = O (ℓ)`
pre-computed small primes and reconstructing with balanced remainders costs `O (m ^ 2 * ℓ)` for the
`m ^ 2` modular coefficient products (each coefficient arithmetic step being constant time) and
`O (m * ℓ ^ 2)` for the CRT reconstruction. The polynomial modular figure keeps the two genuine
`O (m * ℓ ^ 2 + m ^ 2 * ℓ)` contributions — the `O (m * ℓ ^ 2)` reduce/reconstruct terms and the
`O (m ^ 2 * ℓ)` constant-time modular coefficient products — so the `ℕ`-valued estimate is
`m * ℓ ^ 2 + m ^ 2 * ℓ`; the naive schoolbook term `m ^ 2 * ℓ ^ 2`, which the modular method avoids,
does not occur. This is deterministic data, usable without any cost oracle. -/
def polyMulModularBound (m ℓ : ℕ) : ℕ :=
  m * ℓ ^ 2 + m ^ 2 * ℓ

/-- Defining equation of the modular cost bound:
`polyMulModularBound m ℓ = m * ℓ ^ 2 + m ^ 2 * ℓ`, i.e. the explicit polynomial modular
running time `O (m * ℓ ^ 2 + m ^ 2 * ℓ)` written out. -/
theorem polyMulModularBound_eq (m ℓ : ℕ) :
    polyMulModularBound m ℓ = m * ℓ ^ 2 + m ^ 2 * ℓ :=
  rfl

/-- Exercise 4.4.5 (2) [source Exercise 4.17, part (a), the "obvious" algorithm]: determine the
running time of the schoolbook polynomial-multiplication algorithm. For any algorithm whose
operation count `cost m ℓ` at size parameters `(m, ℓ)` is dominated by the concrete right-hand side
`polyMulNaiveBound m ℓ = m ^ 2 * ℓ ^ 2`, the running time is big-`O` of `m ^ 2 * ℓ ^ 2` as the size
parameters tend to infinity, written in the chapter's `=O[atTop]` style over `ℝ`-valued casts. The
hypothesis records the schoolbook loop count (`m ^ 2` products of `ℓ`-bit integers plus `m ^ 2`
accumulations); the conclusion is the part-(a) running-time estimate. -/
theorem polyMul_naive_isBigO (cost : ℕ → ℕ → ℕ)
    (hcost : ∀ m ℓ : ℕ, cost m ℓ ≤ polyMulNaiveBound m ℓ) :
    (fun p : ℕ × ℕ ↦ ((cost p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 ^ 2 * p.2 ^ 2 : ℕ) : ℝ)) :=
  sorry

/-- Exercise 4.4.5 (3) [source Exercise 4.17, part (b), the "modular" algorithm]: design and
analyze a modular polynomial-multiplication algorithm. For any algorithm whose operation count
`cost m ℓ` at size parameters `(m, ℓ)` is dominated by the concrete right-hand side
`polyMulModularBound m ℓ = m * ℓ ^ 2 + m ^ 2 * ℓ`, the running time is big-`O` of
`m * ℓ ^ 2 + m ^ 2 * ℓ` as the size parameters tend to infinity, in the chapter's `=O[atTop]` style
over `ℝ`-valued casts. The hypothesis records the cost of the reduce-multiply-reconstruct schedule
(`O (m * ℓ ^ 2)` to reduce the `~ 2 * m` coefficients modulo the `k = O (ℓ)` word-sized primes,
`O (m ^ 2 * ℓ)` for the `m ^ 2` constant-time modular coefficient products, and `O (m * ℓ ^ 2)`
for the CRT reconstruction); the conclusion is the part-(b) running-time estimate
`O (m * ℓ ^ 2 + m ^ 2 * ℓ)`. -/
theorem polyMul_modular_isBigO (cost : ℕ → ℕ → ℕ)
    (hcost : ∀ m ℓ : ℕ, cost m ℓ ≤ polyMulModularBound m ℓ) :
    (fun p : ℕ × ℕ ↦ ((cost p.1 p.2 : ℕ) : ℝ)) =O[atTop]
      (fun p : ℕ × ℕ ↦ ((p.1 * p.2 ^ 2 + p.1 ^ 2 * p.2 : ℕ) : ℝ)) :=
  sorry

/-- Exercise 4.4.5 (4) [source Exercise 4.17, modular-algorithm correctness bridge]: the modular
algorithm reconstructs the true integer coefficient `(A * B).coeff k` of the product from the
balanced representative of the residue of the modular product `C'` at order `k`. If that residue
`(C').coeff k` is congruent modulo `n` to the true coefficient `(A * B).coeff k`, if it is balanced,
`-n/2 ≤ (C').coeff k < n/2`, and if `n > 2 * M'` for a bound `M'` with
`|(A * B).coeff k| ≤ M'`, then the true coefficient is recovered exactly:
`(A * B).coeff k = (C').coeff k`. This is the coefficient-level bridge tying the recovered residue
`(C').coeff k` to the product coefficient `(A * B).coeff k`, obtained by applying
`Matrix.eq_of_modEq_of_balanced` of `Ch4.Exercise_4_4_3` to the coefficient `c_k = ∑_{i + j = k}
aᵢ bⱼ` of entry (1). -/
theorem polyMul_modular_recovers_coeff (A B C' : Polynomial ℤ) (k : ℕ) {n M' : ℤ}
    (h : (A * B).coeff k ≡ (C').coeff k [ZMOD n]) (hn : 2 * M' < n)
    (hM : |(A * B).coeff k| ≤ M') (hlower : -n ≤ 2 * (C').coeff k)
    (hupper : 2 * (C').coeff k < n) :
    (A * B).coeff k = (C').coeff k :=
  sorry

end Ch4

-- Canonical anchors for this item: the coefficient rule, its range-sum form, the "obvious" and
-- "modular" cost pieces, the chapter's `ℓ`/`len` owner, the modular small-prime data owner, and
-- the balanced-reconstruction chain of §4.4.
#check @Polynomial.coeff_mul
#check @Finset.Nat.sum_antidiagonal_eq_sum_range_succ
#check Finset.Nat.card_antidiagonal
#check @Asymptotics.IsBigO
#check @Polynomial.natDegree_mul_le
#check Matrix.lenBound
#check Ch4.constantTimeModArith
#check Ch4.SmallPrimeFamily
#check Ch4.SmallPrimeFamily.modulus
#check Matrix.eq_of_modEq_of_balanced
#check @Int.ModEq

end


namespace Ch4.PolynomialRAM

open ANTLocal.IntRAM

public def coefficients (m : ℕ) (A : Polynomial ℤ) : List ℤ :=
  (List.range m).map A.coeff

public def modularCoefficient {ell magnitude wordC wordD sizeC : ℕ}
    (F : SourceWordPrimeFamily ell magnitude wordC wordD sizeC)
    (A B : Polynomial ℤ) (i : ℕ) : ℤ :=
  let residues := fun j : Fin F.count ↦
    let reduced : ZMod (F.moduli j) := ((List.range (i + 1)).map fun r ↦
      (A.coeff r : ZMod (F.moduli j)) * (B.coeff (i - r) : ZMod (F.moduli j))).sum
    reduced.val
  leastNonnegativeBalancedResidue (F.family.modulus : ℤ) (CRT.sourceReconstruct F.moduli residues)

public theorem classical_polynomial_actual_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (m M : ℕ), 0 < m → m ≤ M → ∀ A B : Polynomial ℤ,
        A.natDegree < m → B.natDegree < m →
        (∀ i, (A.coeff i).natAbs ≤ M ∧ (B.coeff i).natAbs ≤ M) →
        ComputesWithin program ((m : ℤ) :: (coefficients m A ++ coefficients m B))
          (coefficients (2 * m - 1) (A * B))
          (K * (m : ℝ) ^ 2 * (bitLength M : ℝ) ^ 2) C d := by
  sorry

public theorem modular_polynomial_actual_time (wordC wordD sizeC : ℕ) :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (m M : ℕ), 0 < m → m ≤ M →
      ∀ (F : SourceWordPrimeFamily (bitLength M) (M ^ 2 * m) wordC wordD sizeC)
        (A B : Polynomial ℤ),
        A.natDegree < m → B.natDegree < m →
        (∀ i, (A.coeff i).natAbs ≤ M ∧ (B.coeff i).natAbs ≤ M) →
        let ell := (bitLength M : ℝ)
        let out := (List.range (2 * m - 1)).map (modularCoefficient F A B)
        out = coefficients (2 * m - 1) (A * B) ∧
        ComputesRawWithin program
          (sourceWordPrimeHeader m M F ++ serialize (coefficients m A ++ coefficients m B))
          (serialize out) (K * ((m : ℝ) * ell ^ 2 + (m : ℝ) ^ 2 * ell)) C d := by
  sorry

end Ch4.PolynomialRAM
