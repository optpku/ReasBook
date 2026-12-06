/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourcePrimalityRuntime

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_5_1_ProbabilisticPrimality

/-!
# Assumption 9.5.1: the probabilistic primality test used by Algorithm RP

Under Assumption 9.5.1 the deterministic primality test `IsPrime` of Algorithm RP is replaced by a
probabilistic algorithm with one-sided error: on primes it always outputs `true`, and on composite
inputs it outputs `true` with probability at most `ε`. The bound `τ̄(ℓ)` on its expected running
time for all inputs of bit length at most `ℓ` then satisfies `τ̄(ℓ) = Ω(ℓ)`.

The reusable owner of this assumption is the bundled
`ProbabilisticPrimalityTest` of
`Ch9.Assumption_9_5_1_ProbabilisticPrimality`, which carries the randomized procedure, its
execution measure, `ε` and `τ̄` as concrete data. The two source clauses are recorded below as
atomic labeled bridges: clause (1) is the one-sided error bound `ε`, and clause (2) is the
expected-running-time bound together with `τ̄(ℓ) = Ω(ℓ)`.
-/

open MeasureTheory Filter Asymptotics
open scoped ENNReal

public section

universe u

/-- Assumption 9.5.1 (1): the prime-acceptance half of the one-sided error of the probabilistic
`IsPrime` of §9.4.1. For any probabilistic primality test `T`, a prime input `n` is accepted almost
surely. -/
theorem probabilistic_isPrime_acceptsPrime
    {Ω : Type u} [MeasurableSpace Ω] (T : ProbabilisticPrimalityTest Ω) :
    ∀ n, Nat.Prime n → ∀ᵐ ω ∂T.P, T.test n ω = true := sorry

/-- Assumption 9.5.1 (1): the composite-error half of the one-sided error of the probabilistic
`IsPrime` of §9.4.1. For any probabilistic primality test `T`, a composite input `n` is accepted
with probability at most the error bound `ε = T.ε`. -/
theorem probabilistic_isPrime_errorBounded
    {Ω : Type u} [MeasurableSpace Ω] (T : ProbabilisticPrimalityTest Ω) :
    ∀ n, ¬ Nat.Prime n → T.P {ω | T.test n ω = true} ≤ ENNReal.ofReal T.ε := sorry

/-- Assumption 9.5.1 (2): the expected-running-time bound `τ̄` of the probabilistic `IsPrime` of
§9.4.1. For any probabilistic primality test `T`, the growth clause `τ̄(ℓ) = Ω(ℓ)` holds for the
bound `τ̄ = T.τbar` on the expected running time of `T` for all inputs of bit length at most `ℓ`. -/
theorem probabilistic_isPrime_expectedTime_isBigOmega
    {Ω : Type u} [MeasurableSpace Ω] (T : ProbabilisticPrimalityTest Ω) :
    IsBigOmega atTop T.τbar (fun ℓ : ℕ ↦ (ℓ : ℝ)) := sorry

end

@[expose] public section
namespace AntStatements.Ch9

/-- The actual one-sided RP tester with its composite false-positive and
expected bit-length bounds, including the source Omega(ell) lower scale. -/
def SourceRPTesterAssumptions
    (tester : ANTLocal.RandomIntRAM.Program) (test : SourcePrimalityTest)
    (ε : ℝ) (τ : ℕ → ℝ) : Prop :=
  0 ≤ ε ∧ sourceFalsePositiveBound test ε ∧ SourceProbabilisticPrimalityTime tester test τ

end AntStatements.Ch9
