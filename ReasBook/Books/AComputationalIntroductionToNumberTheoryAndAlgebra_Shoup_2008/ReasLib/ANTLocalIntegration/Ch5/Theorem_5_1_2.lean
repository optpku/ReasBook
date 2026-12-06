/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.Chebyshev

/-!
# Theorem 5.1.2: Chebyshev's explicit lower bound `π(n) ≥ (1/2)(log 2) · n / log n`

Source (Shoup, §5.1, Theorem 5.4, p.106): for every integer `n ≥ 2`,
`π(n) ≥ (1/2)(log 2) · n / log n`, where `log` is the natural logarithm and `π` is the number of
primes at most `n`. The book's `π(n)` is the chapter's canonical real-indexed prime count
`Nat.primeCountingReal`, so the source inequality reads
`(n : ℝ) * Real.log 2 / (2 * Real.log (n : ℝ)) ≤ Nat.primeCountingReal (n : ℝ)`.

The reusable owner is mathlib's `Chebyshev.pi_ge`, which states
`(n * log 2 - log (n + 1)) / log n ≤ π n` for every natural `n`; the explicit numerical shape below
is a source-facing specialization of it through the bridge `Nat.primeCountingReal_def`.
-/

@[expose] public section

namespace Nat

/-- Theorem 5.1.2: Chebyshev's explicit lower bound, `π(n) ≥ (1/2)(log 2) · n / log n` for every
integer `n ≥ 2`. The book's `π(n)` is the chapter's canonical real-indexed prime count
`primeCountingReal` and `log` is `Real.log`, so the assertion reads
`(n : ℝ) * Real.log 2 / (2 * Real.log (n : ℝ)) ≤ primeCountingReal (n : ℝ)`. -/
theorem primeCountingReal_ge_half_log_two_mul_div_log (n : ℕ) (h : 2 ≤ n) :
    (n : ℝ) * Real.log 2 / (2 * Real.log (n : ℝ)) ≤ primeCountingReal (n : ℝ) :=
  by
    change (n : ℝ) * Real.log 2 / (2 * Real.log (n : ℝ)) ≤
      (primeCounting ⌊(n : ℝ)⌋₊ : ℝ)
    rw [Nat.floor_natCast]
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    by_cases hn : 6 ≤ n
    · have hpaux (n' : ℕ) (hn' : 6 ≤ n') : (n' + 1) ^ 2 ≤ (2 : ℕ) ^ n' := by
        induction n', hn' using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hm2 : 2 ≤ m := by omega
          calc
            (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
            _ ≤ 2 * (2 : ℕ) ^ m := Nat.mul_le_mul_left 2 ih
            _ = (2 : ℕ) ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
      have hpR : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ n := by exact_mod_cast hpaux n hn
      have hlogs := Real.log_le_log (by positivity : 0 < ((n : ℝ) + 1) ^ 2) hpR
      rw [Real.log_pow, Real.log_pow] at hlogs
      norm_num at hlogs
      have hnum : (n : ℝ) * Real.log 2 / 2 ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
        linarith
      calc
        _ = ((n : ℝ) * Real.log 2 / 2) / Real.log (n : ℝ) := by rw [div_div]
        _ ≤ _ := (div_le_div_of_nonneg_right hnum hlog.le).trans (Chebyshev.pi_ge n)
    · by_cases h2 : n = 2
      · subst n
        have hp : primeCounting 2 = 1 := by decide
        rw [hp]
        apply (div_le_iff₀ (by positivity)).2
        norm_num
      · have h3 : 3 ≤ n := by omega
        have hp : 2 ≤ primeCounting n :=
          (show 2 ≤ primeCounting 3 by decide).trans (monotone_primeCounting h3)
        have hpR : (2 : ℝ) ≤ (primeCounting n : ℝ) := by exact_mod_cast hp
        apply le_trans ?_ hpR
        apply (div_le_iff₀ (by positivity)).2
        by_cases h4 : n ≤ 4
        · have hnR : (n : ℝ) ≤ 4 := by exact_mod_cast h4
          have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
            (show 2 ≤ (n : ℝ) by exact_mod_cast h)
          nlinarith
        · have h5 : n = 5 := by omega
          subst n
          have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            norm_num
          have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 5)
          norm_num
          linarith

/-- Positivity of the explicit constant `c := (1/2)(log 2)` used in Theorem 5.1.2's lower bound. -/
theorem primeCountingReal_half_log_two_pos : 0 < Real.log 2 / 2 :=
  by positivity

-- Theorem 5.1.2, canonical lower bound in mathlib: `Chebyshev.pi_ge` is the owner of the
-- underlying inequality `(n * log 2 - log (n + 1)) / log n ≤ π n` at natural `n`.
#check Chebyshev.pi_ge

-- Theorem 5.1.2, bridge between the book's `π(n)` and mathlib's `Nat.primeCounting`.
#check Nat.primeCountingReal_def

end Nat
