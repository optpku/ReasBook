/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_2_Ert
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_5_RepeatedSquaring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_5_FirstAttemptTest
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

/-!
# Remark 10.1.5 (source §10.2): `Lₙ ⊆ Zₙ*` and the cost of testing `Lₙ`

The source records that `Lₙ = { α ∈ Zₙ⁺ : α^(n-1) = 1 }` (the repository owner `Ch10.fermatSet n`)
is contained in `Zₙ*`: if `α^(n-1) = 1`, then `α` has the multiplicative inverse `α^(n-2)`. It also
records that membership `α ∈ Lₙ` can be tested in time `O(len(n)^3)` using a repeated-squaring
algorithm, where `len(n) = Nat.size n`.

The four clauses are stated atomically below. Clause (1) is the inclusion `fermatSet n ⊆ unitSet n`
for `2 ≤ n`; without that side condition the claim fails (`α^(n-1)` degenerates at `n ≤ 1`).
Clauses (2) and (3) exhibit the source's unit and its explicit inverse `α^(n-2)`. Clause (4) is the
runtime claim for the concrete test `fermatFirstAttemptTestRun`, whose input-size-indexed cost
`fermatFirstAttemptTestCost` is owned by `Ch10.Remark_10_1_5_FirstAttemptTest`.

Clause (4) charges `len(n)^2` bit operations per residue multiplication and scans the `len(n)`
binary digits of the exponent once, for a total of `O(len(n)^3)`; the multiplier-count bound
`powModBySquaringSteps (n - 1) ≤ 2 * len(n)` is owned by the repeated-squaring foundation.

Statements only; the deferred proof bodies are exactly `:= sorry`.
-/

public section

namespace Ch10

/-- Remark 10.1.5 (1): the source's `Lₙ ⊆ Zₙ*`, for `2 ≤ n`. If `α ∈ Lₙ`, then `α^(n-1) = 1` with
`n - 1 ≠ 0`, so `IsUnit.of_pow_eq_one` makes `α` a unit of `ZMod n`, i.e. `α ∈ unitSet n`. -/
theorem fermatSet_subset_units (n : ℕ) (hn : 2 ≤ n) :
    fermatSet n ⊆ unitSet n :=
  sorry

/-- Remark 10.1.5 (2): every `α ∈ Lₙ` is the underlying residue of a unit `u : (ZMod n)ˣ`, the
source's "`α` has a multiplicative inverse", constructed as `Units.ofPowEqOne α (n-1)`. -/
theorem fermatSet_unit (n : ℕ) (hn : 2 ≤ n) {a : ZMod n} (ha : a ∈ fermatSet n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) = a :=
  sorry

/-- Remark 10.1.5 (3): the source's stated inverse `α⁻¹ = α^(n-2)`. For `α : ZMod n` with
`α^(n-1) = 1` and `2 ≤ n`, the unit constructed from that power relation has inverse with residue
`α^(n-2)`. -/
theorem fermatSet_inv (n : ℕ) (hn : 2 ≤ n) {a : ZMod n} (hpow : a ^ (n - 1) = 1) :
    ((Units.ofPowEqOne a (n - 1) hpow (Nat.sub_ne_zero_of_lt hn) : (ZMod n)ˣ)⁻¹ : ZMod n) =
      a ^ (n - 2) :=
  sorry

/-- Remark 10.1.5 (4): membership `α ∈ Lₙ` is testable in time `O(len(n)^3)` by repeated squaring.
The concrete test `fermatFirstAttemptTestRun` decides `α ≠ 0` together with `α^(n-1) = 1` by
scanning the `len(n)` binary digits of the exponent `n - 1`, which takes at most `2 * len(n)`
multiplications of residues modulo `n`. Charging `len(n)^2` bit operations per multiplication (the
source's `O(len(n)^2)` bound for multiplication modulo `n`), the total cost at the true input size
`len(n) = Nat.size n` is `O(len(n)^3)`; the concrete input-size-indexed cost data
`fermatFirstAttemptTestCost` is owned by `Ch10.Remark_10_1_5_FirstAttemptTest`. -/
theorem fermatFirstAttemptTest_cost_cubic (n : ℕ) :
    Nat.size n ^ 2 * powModBySquaringSteps (n - 1) ≤ 2 * Nat.size n ^ 3 :=
  sorry

/-- Remark 10.1.5 (4): the concrete input-size-indexed cost `fermatFirstAttemptTestCost n s`, at any
admissible input size `s ≥ len(n) = Nat.size n`, is again `O(len(n)^3)` in the source's size, since
`len(n)^2 · 2 * len(n) ≤ 2 * s^3`. -/
theorem fermatFirstAttemptTestCost_cost_cubic {n s : ℕ} (hs : Nat.size n ≤ s) :
    fermatFirstAttemptTestCost n s ≤ 2 * s ^ 3 :=
  sorry

/-- Remark 10.1.5 (4): the source's runtime claim as a polynomial-time statement about the concrete
repeated-squaring test: the input-size-indexed cost `fermatFirstAttemptTestCost n` of the test at
modulus `n` lies in `IsPolynomialTime` (it is `0` off the admissible range and at most
`2 * s^3` on it). -/
theorem fermatFirstAttemptTest_cost_polynomialTime (n : ℕ) :
    Ch3.IsPolynomialTime (fermatFirstAttemptTestCost n) :=
  sorry

theorem fermat_membership_actual_bit_cost :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ n a : ℕ, 1 < n → 0 < a → a < n →
        ANTLocal.IntRAM.ComputesWithin program [(n : ℤ), (a : ℤ)]
          [if (a : ZMod n) ^ (n - 1) = 1 then 1 else 0] (K * (n.size : ℝ) ^ 3) C d := by
  classical
  sorry

end Ch10

end
