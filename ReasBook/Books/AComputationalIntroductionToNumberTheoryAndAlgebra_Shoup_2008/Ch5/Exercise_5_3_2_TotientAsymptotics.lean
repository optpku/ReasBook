/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_1_Totient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ArithmeticFunction.OmegaAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.Data.Nat.Totient

/-!
# Lower bound for Euler's phi function

The preceding exercise (`Ch5/Exercise_5_3_1.lean`) shows that `φ(P_k) = Θ(P_k / log log P_k)`
along the primorials `P_k = p₁ ⋯ p_k`, so Euler's phi function can be as small as
`n / log log n` for infinitely many `n`. This module records the complementary "worst case"
estimate, `φ(n) = Ω(n / log log n)`, i.e. `n / log log n = O(φ(n))` as `n → ∞`.

Following the chapter's convention, `Ω` is expressed as the reversed `Asymptotics.IsBigO`
relation along `Filter.atTop` on `ℕ` (no new `IsOmega` owner is introduced). The proof input is
the exact Euler product `φ(n) / n = ∏ p ∈ primeFactors n, (1 - 1/p)`, together with the existing
estimate `ω(n) = O(log n / log log n)`, which bounds the number of prime factors appearing in that
product. Those are proof inputs, not hypotheses.

`φ` is mathlib's `Nat.totient`, `log` is `Real.log`, and the comparison function is
`fun n ↦ (n : ℝ) / Real.log (Real.log n)`.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics Finset
open scoped ArithmeticFunction.omega

namespace Nat

/-- The infinity norm of `φ` on `ℕ`: for every `n`, the totient is bounded by `n`. The source
statement is an asymptotic lower bound, so this trivial upper estimate is recorded only as a
concrete bound used to normalise the ratio `φ(n) / n`. -/
theorem totient_le_self (n : ℕ) : totient n ≤ n :=
  totient_le n

/-- Euler product for the totient density: for `n ≥ 1`,
`φ(n) / n = ∏ p ∈ n.primeFactors, (1 - 1/p)`, the concrete product over the distinct prime
factors of `n` (mathlib's `Nat.totient_eq_mul_prod_factors` over `ℚ`, cast here to `ℝ`). This is
the input for the lower bound `φ(n) = n · ∏ p, (1 - 1/p)`. -/
theorem totient_div_eq_prodOneSub_primeFactors (n : ℕ) (hn : 0 < n) :
    (totient n : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) :=
  sorry

/-- The Euler product factor is positive and at most one: for `n ≥ 1`,
`0 < ∏ p ∈ n.primeFactors, (1 - 1/p) ≤ 1`. This makes the product a legitimate comparison
function for the asymptotic lower bound. -/
theorem prodOneSub_primeFactors_pos_le_one (n : ℕ) (hn : 0 < n) :
    0 < ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) :=
  sorry

/-- The Euler product factor is at most one: for `n ≥ 1`,
`∏ p ∈ n.primeFactors, (1 - 1/p) ≤ 1`, since every factor `1 - 1/p` with `p ≥ 2` lies in `(0, 1]`.
Together with `Nat.prodOneSub_primeFactors_pos_le_one` this makes the product a bounded, positive
comparison function. -/
theorem prodOneSub_primeFactors_le_one (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) ≤ 1 :=
  sorry

/-- Growth of the Euler product: `∏ p ∈ n.primeFactors, (1 - 1/p)` is eventually as large as a
positive constant multiple of `1 / log log n`. The factor loss is governed by the count
`ω(n)` of distinct prime factors, estimated by
`ArithmeticFunction.cardDistinctFactors_isBigO`. -/
theorem prodOneSub_primeFactors_isOmega_inv_logLog :
    IsBigO atTop (fun n : ℕ ↦ (1 : ℝ) / Real.log (Real.log n))
      (fun n : ℕ ↦ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) :=
  sorry

/-- Upper half of the totient estimate: `φ(n) = O(n / log log n)`. This is a weak consequence of
`φ(n) ≤ n` together with `1 ≤ log log n` eventually; it is recorded so that the main lower bound
can be combined with it into a two-sided asymptotic statement. -/
theorem totient_logLog_isBigO :
    IsBigO atTop (fun n : ℕ ↦ (totient n : ℝ))
      (fun n : ℕ ↦ (n : ℝ) / Real.log (Real.log n)) :=
  sorry

/-- Core lower-bound certificate for the totient: `n / log log n = O(φ(n))` as `n → ∞`,
derived from the Euler product and the bound on the number of distinct prime factors. -/
theorem totient_isOmega_logLog :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) / Real.log (Real.log n))
      (fun n : ℕ ↦ (totient n : ℝ)) :=
  sorry

/-- Explicit-constant reading of the lower bound: there is a positive constant `c` with
`c · n / log log n ≤ φ(n)` for all sufficiently large `n`. -/
theorem totient_isBigO_logLog_withConstant :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, c * ((n : ℝ) / Real.log (Real.log n)) ≤ (totient n : ℝ) :=
  sorry

/-- The lower bound is attained along the primorials: combining the global lower bound with the
`Θ` estimate of Exercise 5.3.1, `n / log log n = O(φ(n))` restricts to
`P_k / log log P_k = O(φ(P_k))` along `k → ∞`. -/
theorem totient_isOmega_logLog_of_isTheta_primorialNth :
    IsBigO atTop (fun k : ℕ ↦ (primorialNth k : ℝ) / Real.log (Real.log (primorialNth k : ℝ)))
      (fun k : ℕ ↦ (totient (primorialNth k) : ℝ)) :=
  sorry

end Nat
