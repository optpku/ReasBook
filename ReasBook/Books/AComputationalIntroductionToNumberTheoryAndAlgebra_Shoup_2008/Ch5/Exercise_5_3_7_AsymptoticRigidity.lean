/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Example_5_10_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev

/-!
# Asymptotic rigidity of the constant in `π(x) ∼ c · x / log x`

Chebyshev's theorem (`Nat.primeCountingReal_isTheta_div_log`) pins the asymptotic shape of the
chapter's prime count `Nat.primeCountingReal`: it is both `O` and `Ω` of `Nat.expectedPrimeCount`,
written `x / log x`. Consequently the proportionality constant in any statement
`π(x) ∼ c · x / log x` is determined uniquely, and in fact equals `1`; this is the reusable core of
Shoup Exercise 5.10 (item label `Exercise 5.3.7`).

The theorem is stated for the chapter's π and the named target `Nat.expectedPrimeCount`, with the
constant `c : ℝ` an explicit parameter. Only the *one-way* rigidity `(π ∼ c · x/log x) → c = 1` is
asserted; no hypothesis that the ratio `π(x)/(x/log x)` tends to a limit is used, and the statement
does not assert the prime number theorem. The prime number theorem, when available, is the
attainability side (`c = 1` is realized), which lives in the source-facing item file.

The proof input is Chebyshev's two-sided bound; the body is `:= sorry` in this stage.
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Nat

/-- Asymptotic-constant rigidity for the chapter's prime count: if `π(x) ∼ c · x / log x` for a
real constant `c`, then `c = 1`. This is the reusable form of Shoup Exercise 5.10, stated over
`Nat.primeCountingReal` and the named target `Nat.expectedPrimeCount`; the only mathematical input
is Chebyshev's theorem, and no assumption that `π(x)/(x/log x)` converges is needed. -/
theorem IsEquivalent_primeCountingReal (c : ℝ)
    (hc : (fun x : ℝ ↦ (primeCountingReal x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ c * expectedPrimeCount x)) :
    c = 1 :=
  sorry

end Nat
