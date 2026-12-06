/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_1_4_SolovayStrassen
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_1_Nonzero
public import Mathlib.Data.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Exercise 10.1.4 (Shoup, §10.3, Exercise 10.4): the Solovay–Strassen Euler test

Source: on input an odd integer `n > 1` and a positive integer `k`, the algorithm draws
`α₁, …, α_k ∈ Zₙ⁺` uniformly, computes `β_i := α_i ^ ((n - 1) / 2)`, and outputs `true` exactly
when `(β₁, …, β_k)` is of the form `(±1, …, ±1)` but is not `(1, …, 1)`. Show that for prime `n`
the algorithm outputs `false` with probability at most `2 ^ (-k)`, and for composite `n` it
outputs `true` with probability at most `2 ^ (-k)`.

The sample space is the source's `Zₙ⁺ = Ch10.millerRabinNonzero n`; a run draws `αs` uniformly and
independently from the finite product `Fin k → ↥(Zₙ⁺)`, so the probability of an event `S` of
`k`-tuples is the exact rational `|S| / |Fin k → ↥(Zₙ⁺)| = |S| / |Zₙ⁺| ^ k`. The Euler test set
`Ch10.eulerSet n`, the power `Ch10.eulerBeta`, and the `Bool`-valued procedure `Ch10.eulerAccept`
(whose `true` output is `(β₁, …, β_k) ∈ {±1}^k` and `∃ i, β_i = -1`) are owned by the flat sibling
module `Ch10/Exercise_10_1_4_SolovayStrassen.lean`. The primary public theorems are the uniform
probabilities of the source's `true` and `false` output events for the composite and prime cases.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {n : ℕ}

/-- If `n > 1` is prime, then every non-zero residue has Euler power `α ^ ((n - 1) / 2)` equal to
`1` or `-1`, i.e. `Zₙ⁺ ⊆ eulerSet n`. -/
theorem millerRabinNonzero_subset_eulerSet_of_prime (hm_gt : 2 < n) (hp : n.Prime) :
    millerRabinNonzero n ⊆ eulerSet n :=
  sorry

/-- All nonzero residues of an odd prime have Euler power ±1. -/
theorem card_eulerSet_of_prime (hm_gt : 2 < n) (hp : n.Prime) :
    Nat.card ({a : ZMod n | a ∈ eulerSet n ∧ a ∈ millerRabinNonzero n}) = n - 1 :=
  sorry

/-- If the Euler power reaches −1, at most half the bases have Euler power ±1. -/
theorem card_eulerSet_mul_two_le_of_composite (hm_odd : Odd n) (hm_gt : 1 < n) (hc : ¬ n.Prime) (hminus : ∃ a : millerRabinNonzero n, eulerBeta n a = -1) :
    2 * Nat.card ({a : ZMod n | a ∈ eulerSet n ∧ a ∈ millerRabinNonzero n}) ≤
      Nat.card (millerRabinNonzero n) :=
  sorry

/-- Half the nonzero residues of an odd prime have Euler power +1. -/
theorem card_eulerBeta_eq_one_of_prime (hm_gt : 2 < n) (hp : n.Prime) :
    Nat.card ({a : (millerRabinNonzero n) | eulerBeta n (a : ZMod n) = 1}) = (n - 1) / 2 :=
  sorry

/-- The test rejects an odd prime only if all sampled Euler powers are +1. -/
theorem falseProbability_le_of_prime (hm_gt : 2 < n) (hp : n.Prime) {k : ℕ} (hk : 0 < k) :
    (Nat.card {αs : Fin k → (millerRabinNonzero n) |
        eulerAccept n (fun a ↦ eulerBeta n (a : ZMod n)) k (fun i ↦ (αs i : ZMod n)) = false} : ℚ) /
        (Nat.card (Fin k → (millerRabinNonzero n)) : ℚ) ≤ (1 / 2 : ℚ) ^ k :=
  sorry

/-- Acceptance needs some −1. If that is possible, every round must land in a set of at most half the bases. -/
theorem trueProbability_le_of_composite (hm_odd : Odd n) (hm_gt : 1 < n) (hc : ¬ n.Prime)
    {k : ℕ} (hk : 0 < k) :
    (Nat.card {αs : Fin k → (millerRabinNonzero n) |
        eulerAccept n (fun a ↦ eulerBeta n (a : ZMod n)) k (fun i ↦ (αs i : ZMod n)) = true} : ℚ) /
        (Nat.card (Fin k → (millerRabinNonzero n)) : ℚ) ≤ (1 / 2 : ℚ) ^ k :=
  sorry

end Ch10

#check @Ch10.eulerAccept_eq_true_iff
#check @Ch10.mem_eulerSet
#check @Ch10.card_millerRabinNonzero
#check @Ch10.millerRabinNonzero
#check @ZMod.euler_criterion_units
#check @ZMod.card_units
#check @Ch10.mem_eulerSet_iff_eulerBeta
