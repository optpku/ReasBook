/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral

/-!
# Conjecture 5.6.1: the sharp square-root error bound for `π(x) - li(x)`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.2 ("The error term in the
prime number theorem"), Conjecture 5.16 (item label "Conjecture 5.6.1"): for every real `x ≥ 2.01`,

  `|π(x) − li(x)| < x^{1/2} log x`.

The prime count `π(x)` is the real-indexed `Nat.primeCountingReal` of `Ch5.Notation_5_1_1`, and
the logarithmic integral `li(x) = ∫_2^x dt / log t` is the interval integral
`∫ t in (2 : ℝ)..x, 1 / Real.log t` owned by `Ch5.Theorem_5_6_1_LogarithmicIntegral`.
The square root `x^{1/2}` is `Real.sqrt x`. The source notes
that this statement is equivalent to the Riemann hypothesis; it is a conjecture, not a theorem of
the source, so it is declared as a proposition.
-/

namespace Nat

@[expose] public section

/-- Conjecture 5.6.1 (Shoup, Conjecture 5.16, §5.5.2): for every real `x ≥ 2.01`, the difference
between the prime count `π(x)` and the logarithmic integral `li(x)` satisfies the sharp bound
`|π(x) − li(x)| < x^{1/2} log x`, where `π` is `Nat.primeCountingReal`, `li` is
`Nat.logarithmicIntegral`, and `x^{1/2}` is `Real.sqrt x`. -/
def primeCountingReal_sub_logarithmicIntegral_lt : Prop :=
  ∀ x : ℝ, 2.01 ≤ x →
    |(primeCountingReal x : ℝ) - logarithmicIntegral x| < Real.sqrt x * Real.log x

end

public theorem primeCountingReal_sub_logarithmicIntegral_lt_iff_riemannHypothesis :
    primeCountingReal_sub_logarithmicIntegral_lt ↔ RiemannHypothesis := by
  sorry

end Nat
