/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Example_9_2_9_HeadsLoop

/-!
# Example 9.2.9: expected running time of the repeated head-waiting loop

Example 9.2.9 runs, on input a positive integer `m`, the algorithm
`k ← 0; repeat b ← {0,1}; if b = 1 then k ← k + 1 until k = m`, which tosses a fair coin until it
shows heads `m` times and uses one unit of time per loop iteration.

The experiment's concrete data — the fair independent coin tape, the waiting times `Lᵢ` for the
`i`-th head, and the iteration count `L = L₁ + ⋯ + Lₘ` — live in the directly importable
foundation module `Ch9.Example_9_2_9_HeadsLoop` as the owner `ProbabilisticAlgorithm.HeadsLoop`.
This file records the source-facing labelled consequences: the additive decomposition of `L`,
the geometric law and expectation `E[Lᵢ] = 2`, the linearity computation `E[L] = 2m`, and the
`O(m)` running-time bound.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal BigOperators Topology

public section

universe u

namespace ProbabilisticAlgorithm

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Example 9.2.9 (1): for positive input `m`, the iteration count is the sum of the waiting times
`L₁ + ⋯ + Lₘ` for the `m` successive heads, written over the source's `1`-based block indices
`i = 1, …, m` (the foundation's `0`-based `Lᵢ` is `H.count (i - 1)`). -/
theorem HeadsLoop.totalHeads_eq_sum_Icc (H : HeadsLoop Ω) (m : ℕ) (ω : Ω) :
    H.totalHeads (m + 1) ω = ∑ i ∈ Finset.Icc 1 (m + 1), H.count (i - 1) ω :=
  sorry

/-- Example 9.2.9 (2): each waiting time `Lᵢ` is the number of loop iterations needed to get the
`i`-th head, with geometric law `P{Lᵢ = k} = 2⁻ᵏ` for `k ≥ 1`. This is the foundation's
`H.count_mass`. -/
theorem HeadsLoop.waitingTime_mass (H : HeadsLoop Ω) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    H.P {ω | H.count i ω = k} = (2 : ℝ≥0∞)⁻¹ ^ k :=
  H.count_mass i hk

/-- Example 9.2.9 (2): the expectation of each waiting time is `E[Lᵢ] = ∫⁻ Lᵢ = 2`. This is the
foundation's `H.expected_count`. -/
theorem HeadsLoop.waitingTime_expected (H : HeadsLoop Ω) (i : ℕ) :
    ∫⁻ ω : Ω, (H.count i ω : ℝ≥0∞) ∂H.P = 2 :=
  H.expected_count i

/-- Example 9.2.9 (3): by linearity of expectation the iteration count on input `m` has
expectation `E[L] = E[L₁] + ⋯ + E[Lₘ] = 2m`; this is the foundation's
`H.expected_count_mul`. -/
theorem HeadsLoop.expected_total (H : HeadsLoop Ω) (m : ℕ) :
    ∫⁻ ω : Ω, (H.totalHeads m ω : ℝ≥0∞) ∂H.P = 2 * m :=
  H.expected_count_mul m

/-- Example 9.2.9 (4): the expected running time of the algorithm on input `m` is `O(m)`; since
`IsBigO` is `ℝ`-valued, the expected iteration count `E[L] : ℝ≥0∞` is passed through `.toReal`. -/
theorem HeadsLoop.expectedTime_isBigO (H : HeadsLoop Ω) :
    IsBigO (atTop : Filter ℕ)
      (fun m : ℕ ↦ (∫⁻ ω : Ω, (H.totalHeads m ω : ℝ≥0∞) ∂H.P).toReal)
      (fun m : ℕ ↦ (m : ℝ)) :=
  sorry

end ProbabilisticAlgorithm

end

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch9

/-- A finite fair-bit RAM program counts tosses until m heads. Its actual output
is the count, each terminal execution costs at most a constant times that count,
and its expected instruction time is O(m). -/
theorem m_heads_actual_linear_time_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ m : ℕ, 0 < m →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)]
        (fun out => ∃ n : ℕ, m ≤ n ∧ out = [(n : ℤ)]) (K * m : ℝ≥0∞) C d ∧
      (∀ fuel s, s ∈ (ANTLocal.RandomIntRAM.run program ANTLocal.RandomIntRAM.noOracles
          [(m : ℤ)] fuel).support → s.status = .done →
        ∃ n : ℕ, m ≤ n ∧ ANTLocal.IntRAM.outputMatches s.core.memory [(n : ℤ)] ∧
          s.time ≤ K * n) ∧
      (∑' n : ℕ, (n : ℝ≥0∞) * ANTLocal.RandomIntRAM.outcomeProbability program
        ANTLocal.RandomIntRAM.noOracles [(m : ℤ)] (fun out => out = [(n : ℤ)])) = 2 * m := by sorry

end AntStatements.Ch9
