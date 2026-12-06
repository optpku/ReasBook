/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Remark 5.1.2: the table of `π(10^{3i})` and the guess `π(x) ≈ x / log x`

Source (Shoup, §5.1, Remark 5.1.2): a motivational heuristic. Table 5.1 records `π(10^{3i})`
for `i = 1, …, 6` together with `x / π(x)` to five decimal places; the successive differences of
the third column are roughly constant (about `6.9`), which suggests that `x / π(x)` grows
logarithmically in `x`. Since `log(10^3) ≈ 6.9`, one is led to guess `x / π(x) ≈ log x`, or
equivalently `π(x) ≈ x / log x` (with `log` the natural logarithm).

The remark introduces no new object. Its `π(x)` is the chapter's canonical real-indexed prime
count `Nat.primeCountingReal` (Notation 5.1.1), the book's `≈` guesses are read as the two-sided
asymptotic order `Asymptotics.IsTheta` of §3.1, and `x / log x` is mathlib's `x / Real.log x`. The
labelled `#check` block below records those canonical owners; the labelled theorem bundle states
the two oriented guesses faithfully — the reciprocal reading `x / π(x) =Θ log x` and the forward
reading `π(x) =Θ x / log x` — together with the base-10 log identity `log(10^3) = 3 · log 10`,
which refines the observed constant step of about `6.9`.

-/

@[expose] public section

open Filter Real

open scoped Asymptotics

namespace Nat

-- Remark 5.1.2: canonical owners of the remark's content. The book's `π(x)` is the chapter's
-- real-indexed prime count, its `log` is `Real.log`, and its `≈` guesses are the two-sided
-- asymptotic order `=Θ`, here in both orientations. These are library facts, not new data.
#check Nat.primeCountingReal
#check Asymptotics.IsTheta
#check Nat.primeCountingReal_isTheta_div_log
#check Real.log

/-- Remark 5.1.2 (1): the reciprocal reading of the guess. Since the successive differences of
`x / π(x)` in Table 5.1 are roughly constant, the source suggests that `x / π(x)` grows
logarithmically in `x`; read over the chapter's real-indexed prime count `Nat.primeCountingReal`
and the natural logarithm `Real.log`, the book's `≈` becomes the two-sided asymptotic order
`x / π(x) =Θ[atTop] log x` as `x → ∞`. -/
theorem primeCountingReal_div_log_isTheta_log :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ x / (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ Real.log x) :=
  sorry

/-- Remark 5.1.2 (2): the forward reading of the guess, "or equivalently `π(x) ≈ x / log x`".
Read over `Nat.primeCountingReal` and `Real.log`, this is the two-sided asymptotic order
`π(x) =Θ[atTop] x / log x`, the same asymptotic claim that Chebyshev's theorem (Theorem 5.1.1)
makes rigorous. -/
theorem primeCountingReal_isTheta_div_log_guess :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) :=
  sorry

/-- Remark 5.1.2 (3): the base-10 observation `log(10^3) ≈ 6.9` as the exact natural-log
identity `log(10^3) = 3 · log 10`, the reason the roughly constant step of about `6.9` in
`x / π(x)` matches one multiplicative factor of `10^3` in `x`. -/
theorem log_ten_pow_three : Real.log ((10 : ℝ) ^ 3) = 3 * Real.log 10 :=
  sorry

-- Table 5.1 stores (x, π(x), x/π(x) scaled by 10^5).
def primeCountingTableFiveOne : List (ℕ × ℕ × ℕ) :=
  [(10^3, 168, 595238), (10^6, 78498, 1273918),
   (10^9, 50847534, 1966664), (10^12, 37607912018, 2659015),
   (10^15, 29844570422669, 3350693), (10^18, 24739954287740860, 4042045)]

theorem primeCountingTableFiveOne_values :
    ∀ (row : ℕ × ℕ × ℕ), row ∈ primeCountingTableFiveOne →
      primeCounting row.1 = row.2.1 ∧
      |(row.1 : ℝ) / row.2.1 - (row.2.2 : ℝ) / 100000| ≤ 1 / 200000 := by
  sorry

end Nat
