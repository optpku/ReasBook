/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exercise 5.5.4: asymptotic strengthening of Bertrand's postulate

Source (Shoup, §5.5.1, Exercise 5.22). Using the prime number theorem (Theorem 5.1, the
source's `π(x) ∼ x / log x`), the source shows that Bertrand's postulate can be strengthened
asymptotically: for every `ε > 0` there exist positive constants `c` and `x₀` such that

  `π ((1 + ε) * x) - π x ≥ c * x / log x`  for all `x ≥ x₀`.

The prime number theorem is a *proof* input, not a hypothesis of the statement: the form proved
here is the unconditional Ω-bound. With the chapter's `Ω` relation `Asymptotics.IsBigOmega` of
Definition 3.2.2, the conclusion reads
`Asymptotics.IsBigOmega atTop (fun x ↦ π ((1 + ε) * x) - π x) (fun x ↦ x / log x)`, and the
source's literal `∃ c, ∃ x₀, ∀ x ≥ x₀` packaging is exposed by the tail companion
`Nat.primeCountingReal_dilatedDiff_atTop_iff_tail` via `Asymptotics.isBigOmega_atTop_iff_tail`.
-/

open Filter Asymptotics

namespace Nat

@[expose] public section

/-- Exercise 5.5.4: asymptotic strengthening of Bertrand's postulate. For every `ε > 0` the count
of primes in the dilated interval `(x, (1 + ε) * x]`, namely `π ((1 + ε) * x) - π x`, is
`Ω(x / log x)`: some positive constant `c` satisfies
`c * (x / log x) ≤ π ((1 + ε) * x) - π x` for all sufficiently large `x`. This is the source's
conclusion `π((1 + ε)x) - π(x) ≥ c · x / log x`, stated with the chapter's `Ω` owner
`Asymptotics.IsBigOmega` at `atTop`; the prime number theorem is used as a proof input and is not
a hypothesis. -/
theorem primeCountingReal_dilatedDiff_isBigOmega (ε : ℝ) (hε : 0 < ε) :
    IsBigOmega atTop
      (fun x : ℝ ↦ (primeCountingReal ((1 + ε) * x) : ℝ) - primeCountingReal x)
      (fun x : ℝ ↦ x / Real.log x) :=
  sorry

/-- Companion to `Nat.primeCountingReal_dilatedDiff_isBigOmega`: the source's literal
`∃ c > 0, ∃ x₀, ∀ x ≥ x₀, c * (x / log x) ≤ π ((1 + ε) * x) - π x` reading, obtained from the
`Ω` statement through `Asymptotics.isBigOmega_atTop_iff_tail`. -/
theorem primeCountingReal_dilatedDiff_atTop_iff_tail (ε : ℝ) (hε : 0 < ε) :
    IsBigOmega atTop
        (fun x : ℝ ↦ (primeCountingReal ((1 + ε) * x) : ℝ) - primeCountingReal x)
        (fun x : ℝ ↦ x / Real.log x) ↔
      ∃ c, 0 < c ∧ ∃ x₀, 0 < x₀ ∧ ∀ x, x₀ ≤ x →
        c * (x / Real.log x) ≤ (primeCountingReal ((1 + ε) * x) : ℝ) - primeCountingReal x :=
  sorry

/-- Companion to `Nat.primeCountingReal_dilatedDiff_isBigOmega`: the dilated difference
`π ((1 + ε) * x) - π x` read as the natural-number interval count
`π ((1 + ε) * x) - π x`, i.e. the number of primes in `(x, (1 + ε) * x]`. This transports the
real-indexed difference across the cast from `Nat.primeCounting`'s difference surface. -/
theorem primeCountingReal_dilatedDiff_eq (ε x : ℝ) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    (primeCountingReal ((1 + ε) * x) : ℝ) - primeCountingReal x =
      ((primeCountingReal ((1 + ε) * x) - primeCountingReal x : ℕ) : ℝ) :=
  sorry

/-- Companion to `Nat.primeCountingReal_dilatedDiff_isBigOmega`: the explicit-constant reading in
the chapter's `Asymptotics.IsBigOWith` style. Since `Ω` is the reverse `O`, there is a positive
constant `C` with `x / log x ≤ C * (π ((1 + ε) * x) - π x)` for all sufficiently large `x`. -/
theorem primeCountingReal_dilatedDiff_isBigOWith (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      IsBigOWith C atTop
        (fun x : ℝ ↦ x / Real.log x)
        (fun x : ℝ ↦ (primeCountingReal ((1 + ε) * x) : ℝ) - primeCountingReal x) :=
  sorry

end

end Nat
