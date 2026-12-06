/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_4_Test
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin

/-!
# Algorithm 10.1.1 (source §10.2)

Algorithm 10.1.1

To test `n` for primality, fix a repetition parameter `k` and choose random elements
`α₁, …, α_k ∈ Zₙ⁺`. If `αᵢ ∈ Lₙ` for all `i = 1, …, k`, output `true`; otherwise output
`false`.

The generic `k`-round procedure is the existing computable
`Ch10.OneSidedPrimalityTest.passes`, which is `decide (∀ i, αs i ∈ T.L)`. The sample domain
`Zₙ⁺` is `Ch10.millerRabinNonzero n`. The true/false verdicts are recorded below.
-/

public section

namespace Ch10

/-
Algorithm 10.1.1: for a repetition parameter `k` and samples `α : Fin k → ZMod n` in `Zₙ⁺`, the
procedure outputs `true` iff every `αᵢ ∈ Lₙ`, and otherwise outputs `false`. The generic
`k`-round procedure is the existing `Ch10.OneSidedPrimalityTest.passes`, with
`Zₙ⁺ = Ch10.millerRabinNonzero n`.
-/
#check @Ch10.OneSidedPrimalityTest.passes
#check @Ch10.OneSidedPrimalityTest.passes_eq_true_iff

/-- Algorithm 10.1.1 (1): for a one-sided primality test `T`, a repetition parameter `k`, and
samples `α₁, …, α_k`, the procedure outputs `true` iff every sample lies in `Lₙ`. -/
theorem oneSidedPrimalityTest_passes_true_iff {n : ℕ} {c : ℝ} (T : OneSidedPrimalityTest n c)
    (k : ℕ) (αs : Fin k → ZMod n) :
    T.passes k αs = true ↔ ∀ i, αs i ∈ T.L :=
  sorry

/-- Algorithm 10.1.1 (2): for a one-sided primality test `T`, a repetition parameter `k`, and
samples `α₁, …, α_k`, the procedure outputs `false` iff some sample lies outside `Lₙ`. -/
theorem oneSidedPrimalityTest_passes_false_iff {n : ℕ} {c : ℝ} (T : OneSidedPrimalityTest n c)
    (k : ℕ) (αs : Fin k → ZMod n) :
    T.passes k αs = false ↔ ∃ i, αs i ∉ T.L :=
  sorry

end Ch10

end
