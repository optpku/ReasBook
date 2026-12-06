/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_3_1
public import Mathlib.Data.ZMod.Units
public import Mathlib.Logic.Function.Iterate

/-!
# Brute-force discrete-log search (source §11.2.1, Algorithm 11.3.1)

Source (Shoup, §11.2.1): on the problem instance of Exercise 11.3.1, initialize `β ← 1` and
`i ← 0`; while `β ≠ α`, update `β ← β · γ` and `i ← i + 1`; then output `i`.

The loop is represented by the total step-indexed state `bruteForceSearch P n`, with counter `n`
and current value `γ ^ n`, the one-visit transition `bruteForceSearchStep`, the loop guard
`bruteForceSearchHalts`, and the output `bruteForceSearchOutput`. Since `α ∈ ⟨γ⟩` and
`orderOf γ = q`, the guard holds at the canonical iteration `P.log < q`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- The loop body of brute-force search: replace `(i, β)` by `(i + 1, β · γ)`, the source's
`β ← β · γ` and `i ← i + 1`. The counter stays in `Fin P.q`, the source's range `0, …, q - 1`. -/
def bruteForceSearchStep (P : discreteLogProblem) :
    Fin P.q × (ZMod P.p)ˣ → Fin P.q × (ZMod P.p)ˣ :=
  fun state ↦ (⟨(state.1.val + 1) % P.q, Nat.mod_lt _ P.hq.pos⟩, state.2 * P.γ)

/-- The state of brute-force search after `n` visits of the loop body, starting from the source's
initialization `(i, β) = (0, 1)`. The counter is `n` reduced to the source range `{0, …, q - 1}`,
and the value is `γ ^ n`; the displayed state is total, including after a halt. -/
noncomputable def bruteForceSearch (P : discreteLogProblem) (n : ℕ) : Fin P.q × (ZMod P.p)ˣ :=
  (bruteForceSearchStep P)^[n] (⟨0, P.hq.pos⟩, 1)

/-- One visit of the source's loop body advances the search state:
`bruteForceSearch P (n + 1) = bruteForceSearchStep P (bruteForceSearch P n)`. -/
theorem bruteForceSearch_succ (P : discreteLogProblem) (n : ℕ) :
    bruteForceSearch P (n + 1) = bruteForceSearchStep P (bruteForceSearch P n) :=
  sorry

/-- The counter after `n` visits is the source's iteration count `n`, taken in the range
`{0, …, q - 1}`. -/
theorem bruteForceSearch_fst (P : discreteLogProblem) (n : ℕ) :
    (bruteForceSearch P n).1 = ⟨n % P.q, Nat.mod_lt n P.hq.pos⟩ :=
  sorry

/-- The current value after `n` visits is `β = γ ^ n`, the source's repeated update
`β ← β · γ` from `β = 1`. -/
theorem bruteForceSearch_snd (P : discreteLogProblem) (n : ℕ) :
    (bruteForceSearch P n).2 = P.γ ^ n :=
  sorry

/-- The loop guard `β ≠ α` of brute-force search: at iteration `n`, the current value equals
`α`. -/
def bruteForceSearchHalts (P : discreteLogProblem) (n : ℕ) : Prop :=
  (bruteForceSearch P n).2 = P.α

/-- The guard satisfied at the canonical exponent: at iteration `P.log`, the current value is
`γ ^ P.log = α`, so brute-force search halts. -/
theorem bruteForceSearch_haltsAt_log (P : discreteLogProblem) :
    bruteForceSearchHalts P P.log :=
  sorry

/-- The source's output `i` for brute-force search, namely the counter at iteration `n`. -/
noncomputable def bruteForceSearchOutput (P : discreteLogProblem) (n : ℕ) : ℕ :=
  (bruteForceSearch P n).1.val

/-- The output at the halting iteration `P.log` is the discrete logarithm `log_γ α`. -/
theorem bruteForceSearchOutput_eq_log (P : discreteLogProblem) :
    bruteForceSearchOutput P P.log = P.log :=
  sorry

/-- Brute-force search halts at iteration `P.log`, and its output there is the discrete logarithm
`log_γ α`. -/
theorem bruteForceSearch_spec (P : discreteLogProblem) :
    bruteForceSearchHalts P P.log ∧ bruteForceSearchOutput P P.log = P.log :=
  sorry

/-- Brute-force search reaches `α` after at most `q` iterations: some `i < q` satisfies the loop
guard. -/
theorem exists_lt_order_bruteForceSearchHalts (P : discreteLogProblem) :
    ∃ i < P.q, bruteForceSearchHalts P i :=
  sorry

end DiscreteLog
