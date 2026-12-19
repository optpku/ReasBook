/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Complex.Basic
public import Mathlib.Probability.Moments.Variance

public section

open Filter Asymptotics

/- Notation 1.2.4: the source's symbol list. In Mathlib, `ℂ`, `ℝ` and `ℤ` are `Complex`,
`Real` and `Int`; the source's positive integers are represented by Mathlib's `ℕ` with positivity hypotheses, so arithmetic-function
statements carry an explicit `0 < n` side condition; the Euler totient `φ` is `Nat.totient`;
the divisor function `τ` is `ArithmeticFunction.sigma 0`, the number of divisors;
the Möbius function `μ` is `ArithmeticFunction.moebius`; `ℜ s` is `Complex.re`; a prime `p`
satisfies `p.Prime`; `gcd (a, b)` and `lcm (a, b)` are `Int.gcd` and `Int.lcm`; `ℙ`, `𝔼`
and `𝕍` are Mathlib probability measures, expectation `∫ ω, X ω ∂μ` and
`ProbabilityTheory.variance X μ`; and `f = O(g)` (or `f ≪ g`) as `n → ∞` is
`Asymptotics.IsBigO Filter.atTop f g`, characterized in `Notation_1_2_4.bigOAtTop`.
-/

/-- A convention: `ε` denoting "a sufficiently small positive number" may always be chosen
positive and below any given positive bound. -/
theorem Notation_1_2_4.smallPositiveThreshold {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε := exists_between hε

/-- `f = O(g)` as `n → ∞` in the source's explicit form: for real-valued `f` and an eventually
nonnegative real-valued `g` it holds `f =O[atTop] g` if and only if there is an integer `M ≥ 1`
and a constant `C > 0` with `|f n| ≤ C * g n` for all `n ≥ M`. -/
@[expose] def Notation_1_2_4.BigOComparisonStatement : Prop :=
  ∀ f g : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ g n) →
    (f =O[atTop] g ↔ ∃ C > 0, ∃ M : ℕ, 1 ≤ M ∧ ∀ n ≥ M, |f n| ≤ C * g n)
