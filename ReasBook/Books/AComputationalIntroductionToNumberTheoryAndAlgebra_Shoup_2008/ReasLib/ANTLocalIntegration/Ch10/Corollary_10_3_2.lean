/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_13_PrimeInterval
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.Data.Real.Basic

/-!
# A positive lower bound on the number of ℓ-bit primes (source §10.3.3, Corollary 10.3.2)

Bertrand's postulate (Theorem 5.8, formalized in §5.2 as Theorem 5.2.1) implies that the number
`π(2^ℓ) − π(2^(ℓ-1))` of ℓ-bit primes is bounded below by `c · 2^(ℓ-1) / ℓ` for some positive
constant `c`, uniformly in `ℓ ≥ 2`. The labeled entry `exists_pos_mul_twoPowPrimeCount_le` states
this on the canonical ℓ-bit count `Ch10.twoPowPrimeCount`.

The source does not fix `c`, so the main entry keeps it existential. The companion theorems expose
the concrete quantitative content of Theorem 5.2.1 at `m = 2^(ℓ-1)`: the raw prime-counting
difference `π(2^(ℓ-1)) < π(2^ℓ)`, the index normalization `2 · 2^(ℓ-1) = 2^ℓ`, and the
transcription onto the chapter's real-indexed prime count `Nat.primeCountingReal`. Getting the
source's `c · 2^(ℓ-1) / ℓ` out of the Theorem 5.2.1 bound `m / (3 · log (2 * m))` needs the extra
step `log (2^ℓ) = ℓ · log 2 ≤ (1 + log 2) · ℓ`, absorbing the additive `log 2` factor; the
constant is therefore existential in the statement and is not fixed here.
-/

@[expose] public section

namespace Ch10

/-- Corollary 10.3.2: Bertrand's postulate (Theorem 5.8) implies that there is a constant
`c > 0` with `π(2^ℓ) − π(2^(ℓ-1)) ≥ c · 2^(ℓ-1) / ℓ` for all `ℓ ≥ 2`, stated on the canonical
ℓ-bit prime count `twoPowPrimeCount ℓ = π(2^ℓ) − π(2^(ℓ-1))`. -/
theorem exists_pos_mul_twoPowPrimeCount_le :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, 2 ≤ l →
      c * (2 : ℝ) ^ (l - 1) / (l : ℝ) ≤ (twoPowPrimeCount l : ℝ) :=
  sorry

/-- Index normalization for the ℓ-bit window: the Bertrand upper endpoint `2 * 2^(ℓ-1)` is
exactly `2^ℓ` for `ℓ ≥ 1`. -/
theorem two_mul_twoPow_sub_one_eq_twoPow {l : ℕ} (hl : 1 ≤ l) :
    2 * 2 ^ (l - 1) = 2 ^ l :=
  sorry

/-- Companion of `Corollary 10.3.2` in canonical Bertrand form at `m = 2^(ℓ-1)`: literally the
instance `Ch5.bertrand_postulate_primeCounting_gt` at `m = 2^(ℓ-1)`, giving the strict lower bound
`2^(ℓ-1) / (3 · log (2 · 2^(ℓ-1)))` on `π(2 · 2^(ℓ-1)) − π(2^(ℓ-1))` for every `ℓ ≥ 2`, jointly
with the normalization `2 · 2^(ℓ-1) = 2^ℓ`, so that the right-hand side is the ℓ-bit prime count
`π(2^ℓ) − π(2^(ℓ-1))`. -/
theorem primeCounting_bertrand_twoPow_gt (l : ℕ) (hl : 2 ≤ l) :
    ((2 : ℝ) ^ (l - 1)) / (3 * Real.log (2 * (2 : ℕ) ^ (l - 1)) : ℝ) <
      (Nat.primeCounting (2 ^ l) : ℝ) - (Nat.primeCounting (2 ^ (l - 1)) : ℝ) :=
  sorry

/-- Companion of `Corollary 10.3.2` in the ℓ-bit prime count owner: the quantitative Bertrand
bound of Theorem 5.2.1 at `m = 2^(ℓ-1)`, read through `twoPowPrimeCount_def` as
`2^(ℓ-1) / (3 · log (2 · 2^(ℓ-1))) < twoPowPrimeCount ℓ` for every `ℓ ≥ 2`. -/
theorem bertrand_twoPow_lt_twoPowPrimeCount (l : ℕ) (hl : 2 ≤ l) :
    ((2 : ℝ) ^ (l - 1)) / (3 * Real.log (2 * (2 : ℕ) ^ (l - 1)) : ℝ) <
      (twoPowPrimeCount l : ℝ) :=
  sorry

/-- Companion of `Corollary 10.3.2` in the chapter's real-indexed prime count
`Nat.primeCountingReal` (Notation 5.1.1): the count `π(2^ℓ) − π(2^(ℓ-1))` of ℓ-bit primes is
`Nat.primeCountingReal (2^ℓ) − Nat.primeCountingReal (2^(ℓ-1))` for `ℓ ≥ 1`. -/
theorem twoPowPrimeCount_eq_primeCountingReal_sub (l : ℕ) (hl : 1 ≤ l) :
    (twoPowPrimeCount l : ℝ) =
      (Nat.primeCountingReal ((2 : ℝ) ^ l) : ℝ) -
        (Nat.primeCountingReal ((2 : ℝ) ^ (l - 1)) : ℝ) :=
  sorry

end Ch10
