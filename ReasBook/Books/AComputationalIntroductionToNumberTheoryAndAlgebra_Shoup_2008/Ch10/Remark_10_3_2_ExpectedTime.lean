/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_4_FirstIteration
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Real.Basic

/-!
# The finite candidate model for the expected RP quantities `E[L]` and `E[Z₁]`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 330.





Each main-loop iteration of Algorithm RP draws its candidate uniformly from `T = {2, …, m}`
(`Ch10.rpCandidates`), the uniform law being given by the weights
`Ch10.rpCandidateWeight m n = 1 / (m - 1)`. On the candidate `n` the iteration performs
`Ch10.firstIterationRounds n k ≤ k` Miller–Rabin tests of cost `(len n)³`, i.e. the per-candidate
cost `Ch10.roundCost n k (len n)`. The concrete expected quantities of the model are the uniform
finite sums

* `Ch10.expectedRPIterationTime m k = ∑ n ∈ T, (1 / (m - 1)) · cost(n, k)` for `E[Z₁]`, and
* `Ch10.expectedNaiveTotalTime m k = ∑ n ∈ T, (1 / (m - 1)) · (m / rpAcceptanceProbability m) ·
  cost(n, k)`

for the naive total `E[Z] = E[L] · E[Z₁]` obtained by multiplying the expected iteration count with
the expected single-iteration time (total expectation, Theorem 9.3 (ii) of §9.4.1). The §9.4.1
density bound `E[L] ≤ |T| / |T₀| = (m - 1) / π(m)` is `Ch10.expectedRPIterationsBound`, together
with the candidate counts `Ch10.rpCandidateCount = |T|`, `π(m) = Nat.primeCounting m` and the closed
form `Ch10.expectedRPIterationsBound_eq`.

The estimates themselves are the source-facing entries of `Ch10.Remark_10_3_2`.
-/

public section

namespace Ch10

/-- The candidate set `T = {2, …, m}` from which each main-loop iteration of Algorithm RP draws `n`,
written as the `Finset` interval `Finset.Icc 2 m`. -/
def rpCandidates (m : ℕ) : Finset ℕ := Finset.Icc 2 m

/-- A single Miller–Rabin test costs `O(ℓ³)` in the input bit length `ℓ = len n`; the finite model
uses the concrete cost bound `ℓ³ = n.size ^ 3` of the source. -/
noncomputable def millerRabinTestCost (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 3

/-- The number of Miller–Rabin rounds that the finite model performs on the candidate `n` for the
`k` sampled residues `αs : Fin k → ZMod n`: the index of the first sampled residue outside
`L′ₙ = millerRabinSet n`, counted inclusive, and `k` when every sampled residue passes. This is
`Ch10.millerRabinRounds` read on the `k` sampled residues of Algorithm MR. -/
noncomputable def millerRabinRoundsOfPowers (n k : ℕ) (αs : Fin k → ZMod n) : ℕ :=
  millerRabinRounds k n αs

/-- The number of rounds performed by the finite model never exceeds the round parameter `k`: the
source's "`MR(n, k)` executes at most `k` iterations of the Miller–Rabin test". -/
theorem millerRabinRoundsOfPowers_le {n k : ℕ} (αs : Fin k → ZMod n) :
    millerRabinRoundsOfPowers n k αs ≤ k := sorry

/-- The number `K₁` of Miller–Rabin rounds performed by the first main-loop iteration of Algorithm
RP on the candidate `n` with round count `k`: on prime `n` all `k` rounds pass, on composite `n`
the models performs a single `O(ℓ³)` test; both are bounded by the source's "`MR(n, k)` executes at
most `k` iterations" (`Ch10.millerRabin_rounds_le`). -/
noncomputable def firstIterationRounds (n k : ℕ) : ℕ :=
  if Nat.Prime n then k else min 1 k

/-- The finite model's round count obeys the source's `K₁ ≤ k` bound. -/
theorem firstIterationRounds_le (n k : ℕ) : firstIterationRounds n k ≤ k := sorry

/-- The cost of one main-loop iteration of Algorithm RP on the candidate `n` of bit length `ℓ` with
round count `k`: the performed round count `K₁ = Ch10.firstIterationRounds n k ≤ k` times the cost
`ℓ³` of a single Miller–Rabin test. -/
noncomputable def roundCost (n k ℓ : ℕ) : ℝ :=
  (firstIterationRounds n k : ℝ) * millerRabinTestCost ℓ

/-- The cost of one main-loop iteration of Algorithm RP on the candidate `n` of bit length
`ℓ = len(n)` with round count `k`: the performed round count
`K₁ = Ch10.firstIterationRounds n k ≤ k` times the cost `Ch10.millerRabinTestCost ℓ = ℓ³` of a
single Miller–Rabin test. This is the
deterministic per-candidate cost `cost(n, k)` from which the expectations of the model are formed. -/
noncomputable def iterationCostAt (n k : ℕ) : ℝ := roundCost n k n.size

/-- The cost `Ch10.iterationCostAt n k` of one main-loop iteration on the candidate `n` is
nonnegative: `K₁` rounds of cost `(len n)³ ≥ 0` each. -/
theorem iterationCostAt_nonneg (n k : ℕ) : 0 ≤ iterationCostAt n k := sorry

/-- Spec bridge for the per-candidate iteration cost: `cost(n, k)` is the performed round count
`Ch10.firstIterationRounds n k` times the `O(ℓ³)` per-test cost `(len n)³` of the source. -/
theorem iterationCostAt_spec (n k : ℕ) :
    iterationCostAt n k = (firstIterationRounds n k : ℝ) * millerRabinTestCost (Nat.size n) :=
  sorry

/-- The uniform probability weight `1 / (m - 1)` that a main-loop iteration of Algorithm RP draws
the candidate `n` from `T = {2, …, m}`; the weights sum to `1` on `T`
(`Ch10.sum_rpCandidateWeight`). -/
noncomputable def rpCandidateWeight (m : ℕ) (n : ℕ) : ℝ := 1 / ((m - 1 : ℕ) : ℝ)

/-- The uniform candidate weights of Algorithm RP sum to `1` on the candidate set `T = {2, …, m}`
for `m ≥ 2`. -/
theorem sum_rpCandidateWeight {m : ℕ} (hm : 2 ≤ m) :
    ∑ n ∈ rpCandidates m, rpCandidateWeight m n = 1 := sorry

/-- The expected running time `E[Z₁]` of a single main-loop iteration of Algorithm RP on input `m`
with round count `k`: the uniform expectation of the per-candidate iteration cost
`Ch10.iterationCostAt n k` over the candidate set `T = {2, …, m}`, i.e.
`∑ n ∈ T, (1 / (m - 1)) · (K₁(n, k) · (len n)³)`. -/
noncomputable def expectedIterationTime (m k : ℕ) : ℝ :=
  ∑ n ∈ rpCandidates m, rpCandidateWeight m n * iterationCostAt n k

/-- The expected running time of a single main-loop iteration of Algorithm RP is nonnegative: it is
a finite sum of nonnegative weighted per-candidate costs. -/
theorem expectedIterationTime_nonneg (m k : ℕ) : 0 ≤ expectedIterationTime m k := sorry

/-- Spec bridge for `E[Z₁]`: the expected single-iteration running time is the uniform weighted sum
`∑ n ∈ T, (1 / (m - 1)) · (Ch10.firstIterationRounds n k · (len n)³)` of the performed round count
times the `O(ℓ³)` per-test cost over the candidate set `T = {2, …, m}`. -/
theorem expectedIterationTime_spec (m k : ℕ) :
    expectedIterationTime m k =
      ∑ n ∈ rpCandidates m,
        rpCandidateWeight m n *
          ((firstIterationRounds n k : ℝ) * millerRabinTestCost (Nat.size n)) :=
  sorry

/-- The source's closed-form probability `P[H₁] = π(m) / (m - 1)` of §9.4.1 that a main-loop
iteration accepts its candidate, where `π = Nat.primeCounting` is the prime-counting function. -/
noncomputable def rpAcceptanceProbability (m : ℕ) : ℝ :=
  (Nat.primeCounting m : ℝ) / ((m - 1 : ℕ) : ℝ)

/-- The §9.4.1 upper bound `E[L] ≤ |T| / |T₀|` on the number of main-loop iterations, hence the
naive expected total running time `E[Z] = E[L] · E[Z₁]` is bounded by
`|T| / |T₀| · E[Z₁]`, written as the uniform sum
`∑ n ∈ T, (1 / (m - 1)) · (m / P[H₁]) · cost(n, k)` through the reciprocal
`|T| / |T₀| = m / rpAcceptanceProbability m` of the acceptance probability
`P[H₁] = rpAcceptanceProbability m = π(m) / (m - 1)`. This is the naive total-time model of
Remark 10.3.2, not the realized expectation under `MR(·, k)`. -/
noncomputable def expectedNaiveTotalTime (m k : ℕ) : ℝ :=
  ∑ n ∈ rpCandidates m,
    rpCandidateWeight m n * ((m : ℝ) / rpAcceptanceProbability m * iterationCostAt n k)

/-- The naive expected total running time is the product of the candidate-factor `|T| / |T₀|` and
the expected single-iteration running time `E[Z₁]`:
`expectedNaiveTotalTime m k = (m / rpAcceptanceProbability m) · expectedIterationTime m k`. -/
theorem expectedNaiveTotalTime_spec (m k : ℕ) :
    expectedNaiveTotalTime m k =
      ((m : ℝ) / rpAcceptanceProbability m) * expectedIterationTime m k := sorry

/-- The naive expected total running time of Algorithm RP is nonnegative. -/
theorem expectedNaiveTotalTime_nonneg (m k : ℕ) : 0 ≤ expectedNaiveTotalTime m k := sorry

/-- The number `|T|` of candidates `T = {2, …, m}` of one main-loop iteration of Algorithm RP. -/
def rpCandidateCount (m : ℕ) : ℕ := (rpCandidates m).card

/-- The number `|T₀|` of prime candidates `T₀ = {n ∈ T : n prime}` of one main-loop iteration of
Algorithm RP, i.e. `π(m) = Nat.primeCounting m` below the input bound `m ≥ 2`. -/
theorem rpPrimeCandidateCount_eq_primeCounting {m : ℕ} (hm : 2 ≤ m) :
    ((rpCandidates m).filter Nat.Prime).card = Nat.primeCounting m := sorry

/-- The source's §9.4.1 upper bound `|T| / |T₀| = (m - 1) / π(m)` on the expected number of
main-loop iterations of Algorithm RP, written through the candidate counts `|T|` and `|T₀|` and the
prime count `π(m) = Nat.primeCounting m`. This is a bound on `E[L]`, not an equality with it. -/
noncomputable def expectedRPIterationsBound (m : ℕ) : ℝ :=
  (rpCandidateCount m : ℝ) / ((rpCandidates m).filter Nat.Prime).card

/-- The §9.4.1 upper bound in the concrete closed form used in the text: `(m - 1) / π(m)` for
`m ≥ 2`. -/
theorem expectedRPIterationsBound_eq {m : ℕ} (hm : 2 ≤ m) :
    expectedRPIterationsBound m = ((m - 1 : ℕ) : ℝ) / (Nat.primeCounting m : ℝ) := sorry

/-- The §9.4.1 bound `E[L] ≤ |T| / |T₀|` is nonnegative for every input bound `m`. -/
theorem expectedRPIterationsBound_nonneg (m : ℕ) : 0 ≤ expectedRPIterationsBound m := sorry

/-- The §9.4.1 bound is the reciprocal `1 / P[H₁]` of the first-iteration acceptance probability
`Ch10.rpAcceptanceProbability m = π(m) / (m - 1)` of Theorem 9.3 (i). -/
theorem expectedRPIterationsBound_eq_inv_acceptance {m : ℕ} (hm : 2 ≤ m) :
    expectedRPIterationsBound m = 1 / rpAcceptanceProbability m := sorry

/-- The number `T₀` of prime candidates below the input bound `m ≥ 2`, the source's
`|T₀| = π(m)` of §9.4.1, written as a subtype of the candidate set `T = {2, …, m}`. -/
def rpPrimeCandidates (m : ℕ) : Finset {n // n ∈ rpCandidates m} :=
  (rpCandidates m).attach.filter (fun n ↦ Nat.Prime n.1)

end Ch10

end
