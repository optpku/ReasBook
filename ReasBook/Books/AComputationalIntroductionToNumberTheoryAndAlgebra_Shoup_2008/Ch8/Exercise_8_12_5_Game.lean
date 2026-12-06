/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log

/-! The fair doubling strategy in Exercise 8.76. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace ProbabilityTheory
namespace Gambler

/-- The sample space of the gambler's game: an infinite sequence of fair-coin outcomes, `true` for
heads and `false` for tails. `X n ω = ω n` is the result of the `n`-th play. -/
abbrev PlaySpace := ℕ → Bool

/-- The fair-coin law on `PlaySpace`: the product of fair Bernoulli trials, the canonical owner
`Measure.infinitePi` applied to `fun _ => bernoulliMeasure true false (1/2)`. Its coordinate
marginals are the mass-`1/2` point masses recorded in `fairCoinMeasure_apply_true` and
`fairCoinMeasure_apply_false`. -/
noncomputable def fairCoinMeasure : Measure PlaySpace :=
  Measure.infinitePi
    (fun _ : ℕ => bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval))

/-- The fair-coin law is a probability measure. -/
instance fairCoinMeasure_isProbabilityMeasure : IsProbabilityMeasure fairCoinMeasure := sorry

/-- The `n`-th coin outcome is heads with probability `1/2`, i.e.
`fairCoinMeasure {ω | ω n = true} = 1/2`. -/
theorem fairCoinMeasure_apply_true (n : ℕ) :
    fairCoinMeasure {ω : PlaySpace | ω n = true} = (1 / 2 : ENNReal) := sorry

/-- The `n`-th coin outcome is tails with probability `1/2`, i.e.
`fairCoinMeasure {ω | ω n = false} = 1/2`. -/
theorem fairCoinMeasure_apply_false (n : ℕ) :
    fairCoinMeasure {ω : PlaySpace | ω n = false} = (1 / 2 : ENNReal) := sorry

/-- Play n stakes 2^n, with opposite payoffs of the same magnitude. -/
def nGap (n : ℕ) (x : Bool) : ℝ := if x then (2 : ℝ)^n else -((2 : ℝ)^n)

/-- Net winnings after n losses, before the next stake. -/
def wealth (n : ℕ) : ℝ := 1 - (2 : ℝ)^n

theorem wealth_eq_sum_losses (n : ℕ) :
    wealth n = ∑ k ∈ Finset.range n, nGap k false := by sorry

theorem wealth_add_two_pow_eq_one (n : ℕ) :
    wealth n + (2 : ℝ)^n = 1 := by
  unfold wealth
  ring

/-- Number of consecutive losses a finite bankroll can fund. Play n is possible
only when the bankroll can cover all earlier losses and the stake 2^n. -/
noncomputable def τRuin (C : ℝ) : ℕ :=
  sInf {n : ℕ | C < (2 : ℝ)^(n + 1) - 1}

theorem bankroll_play_limit (C : ℝ) (hC : 0 ≤ C) :
    (2 : ℝ)^(τRuin C) - 1 ≤ C ∧ C < (2 : ℝ)^(τRuin C + 1) - 1 := by sorry

/-- A first head before the finite play limit yields one dollar. If every
funded play loses, the net winnings are the actual total stakes lost. -/
noncomputable def winnings (C : ℝ) (ω : PlaySpace) : ℝ := by
  classical
  exact if ∃ n < τRuin C, ω n = true then 1 else wealth (τRuin C)

noncomputable def winningsWin (ω : PlaySpace) : ℝ := by
  classical
  exact if ∃ n, ω n = true then 1 else 0

theorem fairCoinMeasure_ae_eventually_heads :
    ∀ᵐ ω ∂fairCoinMeasure, ∃ n, ω n = true := by sorry

end Gambler
end ProbabilityTheory
end
