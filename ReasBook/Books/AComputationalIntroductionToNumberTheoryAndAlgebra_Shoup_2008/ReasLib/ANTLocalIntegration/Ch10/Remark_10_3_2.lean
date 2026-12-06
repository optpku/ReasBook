/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_2_ExpectedTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Remark 10.3.2: the expected running time of Algorithm RP under `MR(·, k)`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 330.






The remark flags this estimate as overly pessimistic: on composite `n` very few Miller–Rabin tests
are performed, and only prime `n` runs all `k` of them. The section's sharper replacement is
`E[Z] = O(ℓ⁴ + k ℓ³)` (equation (10.6)); the naive estimate recorded here is kept as its own clause
rather than merged with (10.6).

The growth variable `l : ℝ` stands for the input bit length `ℓ`; `⌊l⌋₊` casts it into the
`ℕ`-indexed data of `Ch10.Remark_10_3_2_ExpectedTime`, as in `Ch10.Proposition_10_3_9_RunningTime`.
Clause (1) is the §9.4.1 bound `E[L] ≤ |T| / |T₀| = (m - 1) / π(m)`, whose concrete owner is
`Ch10.expectedRPIterationsBound`; this bound (not the realized expectation over `MR(·, k)`, which
accepted composites inflate) is what the remark recalls and is `O(ℓ)`. Clauses (2) and (3) take the
round count `k` as a fixed explicit parameter with `1 ≤ k`, as required by Algorithm MR; the source
does not specify how `k` grows with `ℓ`.

Clause (2) states `E[Z₁] = O(k ℓ³)` for the uniform expectation
`Ch10.expectedIterationTime m k = ∑ n ∈ T, (1 / (m - 1)) · (K₁(n, k) · (len n)³)` of the
per-candidate iteration cost, where the round count `K₁ = Ch10.firstIterationRounds n k ≤ k`
(`Ch10.firstIterationRounds_le`). Clause (3) states the naive total running time
`E[L] · E[Z₁]`, with the `O(ℓ)` iteration-count bound of clause (1) represented by the growth
factor `l`, is `O(k ℓ⁴)`. This estimate is superseded by (10.6), `Ch10.expectedTotalTime_isBigO`.
-/

open Filter Asymptotics

open scoped Asymptotics
open scoped Real

public section

namespace Ch10

/-- Remark 10.3.2 (1): the §9.4.1 bound `E[L] ≤ |T| / |T₀| = (m - 1) / π(m)` on the expected
number of iterations of the main loop of Algorithm RP, with the input bound `m = ⌊l⌋₊` and input bit
length `ℓ = len(m)`, is `O(ℓ)` as `ℓ → ∞`. The finite candidate model
`Ch10.expectedRPIterationsBound m` is the quotient `|T| / |T₀|`, rendered as `(m - 1) / π(m)` for
`m ≥ 2` (`Ch10.expectedRPIterationsBound_eq`); since the divisor counts `π(m) ≫ m / log m` prime
candidates (Prime Number Theorem), this quotient is `O(ℓ)` with `ℓ = len(m)`.
This is the bound quotient, not the realized expectation `E[L]` under `MR(·, k)`, which accepted
composites inflate; it is k-free. -/
theorem expectedRPIterationsBound_isBigO :
    Asymptotics.IsBigO atTop (fun l : ℝ ↦ expectedRPIterationsBound ⌊l⌋₊)
      (fun l : ℝ ↦ l) :=
  sorry

/-- Remark 10.3.2 (2): for a fixed round count `k ≥ 1`, the expected running time `E[Z₁]` of a
single main-loop iteration of Algorithm RP under `IsPrime = MR(·, k)` is `O(k ℓ³)` as the input bit
length `ℓ = len(m) → ∞`. Here `E[Z₁]` is the uniform expectation
`Ch10.expectedIterationTime ⌊l⌋₊ k = ∑ n ∈ T, (1 / (m - 1)) · (K₁(n, k) · (len n)³)`
(`Ch10.expectedIterationTime_spec`) of the per-candidate iteration cost, and the source's reading
"`MR(n, k)` executes at most `k` iterations of the Miller–Rabin test, and each such test takes time
`O(ℓ³)`" bounds it through `K₁ = Ch10.firstIterationRounds n k ≤ k`
(`Ch10.firstIterationRounds_le`) and `Ch10.millerRabinTestCost ℓ = ℓ³`. The round count `k` is
explicit: on prime candidates all `k` rounds are performed, so a k-free `O(ℓ³)` claim is false. -/
theorem expectedSingleIterationTime_isBigO (k : ℕ) (hk : 1 ≤ k) :
    Asymptotics.IsBigO atTop (fun l : ℝ ↦ expectedIterationTime ⌊l⌋₊ k)
      (fun l : ℝ ↦ (k : ℝ) * l ^ 3) :=
  sorry

/-- Remark 10.3.2 (3): the naive expected total running time of Algorithm RP under
`IsPrime = MR(·, k)`, obtained by multiplying the `O(ℓ)` iteration-count bound `E[L]` of clause (1)
with the expected single-iteration running time `E[Z₁]` of clause (2), is `O(k ℓ⁴)` as `ℓ → ∞`, for
a fixed round count `k ≥ 1`. The first factor is the growth factor `l` standing for the iteration
bound `E[L]`; the second is `E[Z₁] = expectedIterationTime ⌊l⌋₊ k`. This is the estimate the remark
calls overly pessimistic, because composite candidates consume very few rounds; it is superseded by
(10.6), `Ch10.expectedTotalTime_isBigO`, and is not an instance of that sharpened bound. -/
theorem expectedNaiveTotalTimeBound_isBigO (k : ℕ) (hk : 1 ≤ k) :
    Asymptotics.IsBigO atTop (fun l : ℝ ↦ l * expectedIterationTime ⌊l⌋₊ k)
      (fun l : ℝ ↦ (k : ℝ) * l ^ 4) :=
  sorry

/-- Remark 10.3.2 (3), companion: the naive expected total running time model
`Ch10.expectedNaiveTotalTime = (m / P[H₁]) · E[Z₁]` of Algorithm RP under `IsPrime = MR(·, k)` is
`O(ℓ⁴)` for a fixed round count `k ≥ 1`, matching the `O(k ℓ⁴)` estimate of clause (3) because `k`
is a constant. This links the concrete naive total-time datum to the growth factor `l^4` used in
the remark. -/
theorem expectedNaiveTotalTime_isBigO (k : ℕ) (hk : 1 ≤ k) :
    Asymptotics.IsBigO atTop (fun l : ℝ ↦ expectedNaiveTotalTime ⌊l⌋₊ k)
      (fun l : ℝ ↦ l ^ 4) :=
  sorry

theorem expected_RP_iteration_count_linear :
    ∃ A : ℝ, 0 < A ∧ ∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      ((m - 1 : ℕ) : ℝ) / ANTLocal.Primality.normalizer m k ≤ A * (m.size : ℝ) := by
  sorry

theorem RP_naive_actual_expected_time :
    ∃ first total : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      let ℓ : ℝ := m.size
      ANTLocal.RandomIntRAM.ExpectedWithin first [(m : ℤ), (k : ℤ)]
        (fun out ↦ ∃ n : ℕ, 2 ≤ n ∧ n ≤ m ∧ (out = [(n : ℤ), 0] ∨ out = [(n : ℤ), 1]))
        (ENNReal.ofReal (A * k * ℓ ^ 3)) C d ∧
      ANTLocal.RandomIntRAM.ExpectedWithin total [(m : ℤ), (k : ℤ)]
        (ANTLocal.RandomPrime.rangeOutput m) (ENNReal.ofReal (A * k * ℓ ^ 4)) C d ∧
      ANTLocal.RandomPrime.HasOutputLaw total [(m : ℤ), (k : ℤ)] (ANTLocal.Primality.rpMass m k) := by
  sorry

end Ch10
