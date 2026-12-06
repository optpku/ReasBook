/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Algorithm_11_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import Mathlib.Data.Nat.Size

/-!
# Remark 11.3.1 (§11.2.1): correctness, halting, and running time of brute-force search

Source (Shoup, §11.2.1): Algorithm 11.3.1 brute-force search "is clearly correct, and the main
loop will always halt after at most `q` iterations (assuming, as we are, that `α ∈ G`). So the
total running time is `O(q · len(p)²)`."

The assumption `α ∈ G` is the field `P.hmem` of the problem instance
`DiscreteLog.discreteLogProblem` of Exercise 11.3.1, and `P.log` is the discrete logarithm
`log_γ α` in range `{0, …, q - 1}`. The search state, guard, and output are those of
`Ch11.Algorithm_11_3_1_Search`; `len` is `Nat.size`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section


namespace DiscreteLog

/-- The per-visit cost of brute-force search in the source's `len(p)²` model: each visit of the
loop body performs one group multiplication `β ← β · γ` together with the test `β = α`, which is
charged `len(p)²` with `len = Nat.size`. -/
noncomputable def bruteForceStepCost (P : discreteLogProblem) : ℕ :=
  Nat.size P.p ^ 2

/-- Defining equation of `bruteForceStepCost`. -/
theorem bruteForceStepCost_eq (P : discreteLogProblem) :
    bruteForceStepCost P = Nat.size P.p ^ 2 :=
  rfl

/-- The cumulative work of brute-force search through step `n` under the per-visit cost model
`bruteForceStepCost`: the `n` completed body visits before step `n` together with the test `β = α`
performed at step `n`, each charged `bruteForceStepCost P`, so that the work is monotone in `n`. -/
noncomputable def bruteForceWorkTo (P : discreteLogProblem) (n : ℕ) : ℕ :=
  (n + 1) * bruteForceStepCost P

/-- The source's total work of brute-force search: the cumulative work up to and including the
halting iteration `P.log`, where the loop stops because `γ ^ P.log = α`. -/
noncomputable def bruteForceOpCount (P : discreteLogProblem) : ℕ :=
  bruteForceWorkTo P P.log

/-- Defining equation of `bruteForceWorkTo`. -/
theorem bruteForceWorkTo_eq (P : discreteLogProblem) (n : ℕ) :
    bruteForceWorkTo P n = (n + 1) * bruteForceStepCost P :=
  rfl

/-- Defining equation of `bruteForceOpCount`. -/
theorem bruteForceOpCount_eq (P : discreteLogProblem) :
    bruteForceOpCount P = bruteForceWorkTo P P.log :=
  rfl

/-- The total work of the loop measured in `len(p)²` units is at most one step per iteration of the
main loop; since the loop halts within `P.q` iterations, the total operation count is bounded by
`q * len(p)²`. -/
theorem bruteForceOpCount_le (P : discreteLogProblem) :
    bruteForceOpCount P ≤ P.q * Nat.size P.p ^ 2 :=
  sorry

/-- Remark 11.3.1 (1): brute-force search is correct — the loop halts at the discrete logarithm
`P.log` and the output there is that logarithm `log_γ α`. -/
theorem remark_11_3_1_correct (P : discreteLogProblem) :
    bruteForceSearchHalts P P.log ∧ bruteForceSearchOutput P P.log = P.log :=
  sorry

/-- Remark 11.3.1 (2): assuming `α ∈ G` (the field `P.hmem`), the main loop always halts after at
most `q` iterations. -/
theorem remark_11_3_1_halts (P : discreteLogProblem) :
    ∃ i < P.q, bruteForceSearchHalts P i :=
  sorry

/-- Remark 11.3.1 (3): the total running time is `O(q · len(p)²)`. The running time is the
cumulative loop work `bruteForceOpCount P` through the halting iteration `P.log`, and the bound is
the explicit budget `P.q * Nat.size P.p ^ 2`, i.e. at most `q` iterations each within the
input-length factor `len(p)²` with `len = Nat.size`. -/
theorem remark_11_3_1_runningTime (P : discreteLogProblem) :
    bruteForceOpCount P ≤ P.q * Nat.size P.p ^ 2 :=
  sorry

theorem bruteForceDiscreteLog_bitTime :
    ∃ code : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ P : discreteLogProblem,
        ANTLocal.IntRAM.ComputesWithin code
          [(P.p : ℤ), (P.q : ℤ), ((P.γ : ZMod P.p).val : ℤ), ((P.α : ZMod P.p).val : ℤ)]
          [(P.log : ℤ)] (K * P.q * P.p.size^2) C d :=
  sorry

end DiscreteLog

end
