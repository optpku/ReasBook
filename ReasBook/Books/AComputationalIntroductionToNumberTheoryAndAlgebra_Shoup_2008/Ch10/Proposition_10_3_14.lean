/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_14_RandomBitPrimeTrace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_14_RuntimeCost

/-!
# Proposition 10.3.14: the output distribution and running time of Algorithm `RP′`

Source (Shoup, §10.3.3, Proposition 10.3.14): if the output of Algorithm `RP′` is prime, then
every `ℓ`-bit prime is equally likely, and the expected running time is
`O(ℓ⁴ + k ℓ³)`. By doing some trial division as in §10.3.2 this is reduced to
`O(ℓ⁴ / len(ℓ) + k ℓ³)`.

The run-level probability statement is owned by the sibling foundation module
`Ch10.Proposition_10_3_14_RandomBitPrimeTrace`, which records one `RP′` run as
`Ch10.RandomBitPrimeTrace` and identifies its conditional output law with the uniform law on the
`ℓ`-bit primes. The runtime data `roundCostRPBit`, `trialDivisionCost`, `trialDivisionCount`,
`expectedRuntimeRPBit` and `expectedRuntimeRPBitTrial` are owned by
`Ch10.Proposition_10_3_14_RuntimeCost`. This file owns the three labelled clauses; the foundation
theorems `RandomBitPrimeTrace.cond_output_eq_apply`, `expectedRuntimeRPBit_isBigO_of_le` and
`expectedRuntimeRPBitTrial_isBigO_of_le` are the corresponding unlabelled re-export bridges. The
dictionary `len(a) = Nat.size a` follows `Ch4.Remark_4_10_1`; the growth variable is the natural
bit length `ℓ → ∞`, while the auxiliary Miller–Rabin parameter `k` is fixed.
-/

open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

public section

namespace Ch10

/-- Proposition 10.3.14 (1): conditionally on the event that its output is prime, Algorithm `RP′`
outputs every `ℓ`-bit prime with the same probability: for distinct primes `p` and `p′` in the
`ℓ`-bit interval `{2^(ℓ-1), …, 2^ℓ − 1}`, the conditional masses of `{p}` and `{p′}` under the
output conditioned on `{output is prime}` are equal. The run is described by
`Ch10.RandomBitPrimeTrace`, whose output law
`Ch10.RandomBitPrimeTrace.output_law` states that a halt returns the accepted uniform candidate;
the foundation bridge `Ch10.RandomBitPrimeTrace.cond_output_eq_apply` is the unlabelled form. -/
theorem RandomBitPrimeTrace.cond_output_eq {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) {p p' : ℕ}
    (hp : Nat.Prime p) (hp_mem : p ∈ randomBitPrimeCandidates l)
    (hp' : Nat.Prime p') (hp'_mem : p' ∈ randomBitPrimeCandidates l) (hne : p ≠ p') :
    T.P[T.output ⁻¹' {p} | RandomBitPrimeTrace.output_prime_event T] =
      T.P[T.output ⁻¹' {p'} | RandomBitPrimeTrace.output_prime_event T] := sorry

/-- Proposition 10.3.14 (2): the expected running time `Ch10.expectedRuntimeRPBit` of Algorithm
`RP′` is `O(ℓ⁴ + k ℓ³)` along `ℓ → ∞` for a fixed auxiliary Miller–Rabin parameter `k ≥ 1`. Each
round samples a uniform `ℓ`-bit candidate and runs the `k`-round Miller–Rabin test, costing
`Ch10.roundCostRPBit l k = ℓ⁴ + k ℓ³`; by the prime density of the `ℓ`-bit interval
(`Nat.primeCounting (2^ℓ) − Nat.primeCounting (2^(ℓ-1))`, Bertrand's postulate, Theorem 5.8) the
expected round count `Ch10.expectedRoundCountRPBit` is `O(ℓ)`. -/
theorem expectedRuntimeRPBit_isBigO (k : ℕ) (hk : 1 ≤ k)
    (hround : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, expectedRoundCountRPBit l ≤ C * (l : ℝ)) :
    IsBigO atTop (fun l : ℕ ↦ expectedRuntimeRPBit l k)
      (fun l : ℕ ↦ (l : ℝ) ^ 4 + (k : ℝ) * (l : ℝ) ^ 3) := sorry

/-- Proposition 10.3.14 (3): by doing trial division as in §10.3.2, the expected running time
`Ch10.expectedRuntimeRPBitTrial` of Algorithm `RP′` is reduced to
`O(ℓ⁴ / len(ℓ) + k ℓ³)` along `ℓ → ∞` for a fixed auxiliary Miller–Rabin parameter `k ≥ 1`. Here
`len(a) = Nat.size a` and `Ch10.trialDivisionCost l = ℓ⁴ / len(ℓ)` is the trial-division cost of
one candidate, with `Ch10.trialDivisionCount n = Nat.primeCounting (Nat.size n)` trial divisions
per candidate; trial division replaces the `ℓ⁴` candidate cost of each round while the cost
`k ℓ³` of the `k` Miller–Rabin rounds remains, and the expected round count
`Ch10.expectedRoundCountRPBit` is `O(ℓ)`. -/
theorem expectedRuntimeRPBit_isBigO_trialDivision (k : ℕ) (hk : 1 ≤ k)
    (hround : ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, expectedRoundCountRPBit l ≤ C * (l : ℝ)) :
    IsBigO atTop (fun l : ℕ ↦ expectedRuntimeRPBitTrial l k)
      (fun l : ℕ ↦ (l : ℝ) ^ 4 / (Nat.size l : ℝ) + (k : ℝ) * (l : ℝ) ^ 3) := sorry

end Ch10
end

#check ANT.Ch10.fixed_bit_random_prime_generation
