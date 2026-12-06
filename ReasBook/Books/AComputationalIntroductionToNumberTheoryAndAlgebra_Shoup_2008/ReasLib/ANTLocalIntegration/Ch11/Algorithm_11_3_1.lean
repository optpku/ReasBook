/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Algorithm_11_3_1_Search

/-!
# Algorithm 11.3.1 (§11.2.1): brute-force search for the discrete logarithm

Source (Shoup, §11.2.1): initialize `β ← 1` and `i ← 0`; while `β ≠ α`, update `β ← β · γ` and
`i ← i + 1`; output `i`.

The concrete transition, total step-indexed state, guard, and output are the reusable primitives
of `Ch11.Algorithm_11_3_1_Search`. The labeled entry `DiscreteLog.algorithm_11_3_1` is the
source's initialised state `(i, β) = (0, 1)` on the problem instance of Exercise 11.3.1, with
companions recording initialization, the loop body, output correctness, and halting within `q`
iterations. The `while` loop is represented by a total iterate plus the guard
`bruteForceSearchHalts`; its canonical halting index is `P.log < q`, not an existential witness.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Algorithm 11.3.1 (§11.2.1) brute-force search: the source's initialised state with `β = 1`
and `i = 0` on the discrete-log problem instance `P` of Exercise 11.3.1. -/
noncomputable def algorithm_11_3_1 (P : discreteLogProblem) : Fin P.q × (ZMod P.p)ˣ :=
  bruteForceSearch P 0

/-- Algorithm 11.3.1 (1): the source's initialization `β ← 1` and `i ← 0`. -/
theorem algorithm_11_3_1_init (P : discreteLogProblem) :
    algorithm_11_3_1 P = (⟨0, P.hq.pos⟩, 1) :=
  sorry

/-- Algorithm 11.3.1 (2): the counter at the start is `i = 0`. -/
theorem algorithm_11_3_1_i (P : discreteLogProblem) :
    (algorithm_11_3_1 P).1.val = 0 :=
  sorry

/-- Algorithm 11.3.1 (3): the starting value is `β = 1`. -/
theorem algorithm_11_3_1_beta (P : discreteLogProblem) :
    (algorithm_11_3_1 P).2 = 1 :=
  sorry

/-- Algorithm 11.3.1 (4): one loop-body visit applies `β ← β · γ` and `i ← i + 1` to the
step-indexed search state. -/
theorem algorithm_11_3_1_step (P : discreteLogProblem) (n : ℕ) :
    bruteForceSearch P (n + 1) = bruteForceSearchStep P (bruteForceSearch P n) :=
  sorry

/-- Algorithm 11.3.1 (5): the loop guard `β ≠ α` is reached at the discrete-log exponent, since
`γ ^ P.log = α`. -/
theorem algorithm_11_3_1_haltsAt_log (P : discreteLogProblem) :
    bruteForceSearchHalts P P.log :=
  sorry

/-- Algorithm 11.3.1 (6): the source's output `i` is the discrete logarithm `log_γ α`. -/
theorem algorithm_11_3_1_output (P : discreteLogProblem) :
    bruteForceSearchOutput P P.log = P.log :=
  sorry

/-- Algorithm 11.3.1 (7): the loop halts within `q` iterations, so the search never needs more
than `q` visits before reaching `α`. -/
theorem algorithm_11_3_1_halts (P : discreteLogProblem) :
    ∃ i < P.q, bruteForceSearchHalts P i :=
  sorry

/-- Search from (0, 1), testing each state before taking the next step. -/
def bruteForceRun (P : discreteLogProblem) : ℕ → ℕ → (ZMod P.p)ˣ → Option ℕ
  | 0, _, _ => none
  | fuel+1, i, b => if b = P.α then some i else bruteForceRun P fuel (i+1) (b * P.γ)

theorem bruteForceRun_eq_log (P : discreteLogProblem) :
    bruteForceRun P P.q 0 1 = some P.log :=
  sorry

end DiscreteLog
