/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_1_Primorial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_1_Totient

/-!
# Exercise 5.3.1: Euler's phi on primorials is `Θ(P_k / log log P_k)`

Source (Shoup, §5.3, printed there as Exercise 5.4): for each positive integer `k`, let `P_k`
denote the product of the first `k` primes; show that `φ(P_k) = Θ(P_k / log log P_k)`, where `φ`
is Euler's phi function.

The book's `k`-th prime `p_k` is the project's one-indexed `Nat.nthPrimeOneIndexed k`, and
`P_k = p₁ p₂ ⋯ p_k` is the concrete product `Nat.primorialNth k` from
`Ch5/Exercise_5_3_1_Primorial.lean`; `φ` is mathlib's `Nat.totient`, `log` is `Real.log`, and `Θ`
is `Asymptotics.IsTheta` along `Filter.atTop`. The asymptotic theorem
`Nat.primorialNth_totient_isTheta` (and its reversed source-facing form
`Nat.primorialNth_totient_isTheta_left`) lives in `Ch5/Exercise_5_3_1_Totient.lean`, together with
the ratio and explicit-constant companions and the evaluation
`Nat.totient_primorialNth_eq_prod_sub_one`.

No proof is written in this stage; every theorem body is `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.3.1: for each positive integer `k`, with `P_k` the product of the first `k`
primes, Euler's phi satisfies `φ(P_k) = Θ(P_k / log log P_k)`. The book's `φ(P_k)` is
`Nat.totient (primorialNth k)` and its `log log P_k` is
`Real.log (Real.log (primorialNth k : ℝ))`. Since `1 ≤ k` holds eventually along `k → ∞`, the
two-sided comparison is supplied by the core owner `Nat.primorialNth_totient_isTheta` of
`Ch5.Exercise_5_3_1_Totient`; the positivity of the index appears in the pointwise side lemma
`Nat.primorialNth_one_lt` and in `Nat.primorialNth_log_log_pos`. -/
theorem primorialNth_totient_isTheta_source :
    IsTheta atTop (fun k : ℕ ↦ (primorialNth k : ℝ) / Real.log (Real.log (primorialNth k : ℝ)))
      (fun k : ℕ ↦ (totient (primorialNth k) : ℝ)) :=
  sorry

end Nat
