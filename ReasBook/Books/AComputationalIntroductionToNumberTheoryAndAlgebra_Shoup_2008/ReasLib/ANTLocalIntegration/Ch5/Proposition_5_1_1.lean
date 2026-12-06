/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proposition 5.1.1: `π(x) = Ω(x / log x)`

Source (Shoup, §5.1, Proposition 5.1.1): as a consequence of Chebyshev's theorem,
`π(x) = Ω(x / log x)` for real `x → ∞`. The source proof sets `c = (log 2) / 2` and, for every
real `x ≥ 2`, derives the chain `π(x) = π(⌊x⌋) ≥ c⌊x⌋ / log⌊x⌋ ≥ c(x - 1) / log x`.

The book's `π(x)` is the chapter's real-indexed prime count `Nat.primeCountingReal`
(`Nat.primeCounting` read at `⌊x⌋₊`), owned by `Ch5.Notation_5_1_1`, and the book's `Ω` is
the chapter's `Asymptotics.IsBigOmega` of Definition 3.2.2. The main labeled entry states the
`Ω` relation at `atTop`; the companion `Nat.primeCountingReal_floor_div_log_ge` records the
source's first floor-based explicit-constant bound on `x ≥ 2`, and
`Nat.div_log_isBigO_primeCountingReal` is the equivalent `O`-direction view.
-/

open Filter Asymptotics

namespace Nat

@[expose] public section

/-- Proposition 5.1.1: `π(x) = Ω(x / log x)` for real `x`, i.e. there is a positive constant `c`
with `c * (x / log x) ≤ π(x)` for all sufficiently large real `x`. The book's `π` is the
real-indexed prime count `primeCountingReal` and the book's `Ω` is `Asymptotics.IsBigOmega`. It is
a consequence of Chebyshev's theorem, `π(x) = Θ(x / log x)` (Theorem 5.1.2). -/
theorem primeCountingReal_isBigOmega_div_log :
    IsBigOmega atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) :=
  sorry

/-- Proposition 5.1.1, explicit-constant form: for some positive constant `c` (the source takes
`c = (log 2) / 2`) and every real `x ≥ 2`, one has
`c * (⌊x⌋₊ : ℝ) / log ⌊x⌋₊ ≤ π(x)`, the first lower bound of the source's displayed chain
`π(x) = π(⌊x⌋) ≥ c⌊x⌋ / log⌊x⌋ ≥ c(x - 1) / log x`. -/
theorem primeCountingReal_floor_div_log_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      c * (⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊ ≤ (primeCountingReal x : ℝ) :=
  sorry

/-- Equivalent `O`-direction view of the main theorem: the comparison function `x / log x` is
`O[atTop]` of the prime count, i.e. `(fun x : ℝ ↦ x / log x) =O[atTop] (fun x ↦ π(x))`. This is
the `Asymptotics.isBigOmega_iff_isBigO` reading of
`Nat.primeCountingReal_isBigOmega_div_log` rather than a displayed formula of the source, and it
is the direction used by downstream asymptotic composition. -/
theorem div_log_isBigO_primeCountingReal :
    (fun x : ℝ ↦ x / Real.log x) =O[atTop] (fun x : ℝ ↦ (primeCountingReal x : ℝ)) :=
  sorry

end

end Nat
