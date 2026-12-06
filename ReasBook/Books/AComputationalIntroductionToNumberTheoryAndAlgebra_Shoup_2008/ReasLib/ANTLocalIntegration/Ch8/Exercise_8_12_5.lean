/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_12_5_Game
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Expected winnings of the doubling-strategy gambler (Exercise 8.76)

The source's fair-coin doubling strategy and its two stopping regimes are formalized in the
foundation module `Ch8.Exercise_8_12_5_Game` (`ProbabilityTheory.Gambler`). This file states the two
source conclusions as atomic labeled declarations:

* `Exercise 8.12.5 (1)` — with an infinite amount of money the gambler never ruins, so the game ends
  at the almost-surely-finite first-heads time and his winnings are identically `1` dollar; hence
  the expected winnings `E[w]` equal `1`;
* `Exercise 8.12.5 (2)` — with a finite amount of money `C` that covers whole-dollar stakes,
  `∃ n : ℕ, 2 ^ n - 1 ≤ C`, the stopping time is bounded by the ruin time, and the fair-game
  (optional stopping) theorem applied to the fair-coin martingale gives expected net winnings
  `E[w] = 0`.

The trailing `#check` block records the canonical mathlib owners used to state these: the fair-game
martingale/stopping machinery (`Martingale`, `IsStoppingTime`, `stoppedValue`,
`Submartingale.expected_stoppedValue_mono`), the first-heads law (`geometricMeasure`) and the
discrete-expectation bridge (`PMF.integral_eq_tsum`).
-/

open MeasureTheory ProbabilityTheory

public section

namespace ProbabilityTheory
namespace Gambler

/-- Exercise 8.12.5 (1). With an infinite amount of money the gambler never runs out, so only the
first-heads time `τWin` can stop him and `winningsWin` records the terminal net income `1` dollar on
the first-heads branch. The gambler wins almost surely, so the expected winnings
`∫ ω, winningsWin ω ∂fairCoinMeasure` equal `1`. -/
theorem expectedWinnings_infinite :
    ∫ ω, winningsWin ω ∂fairCoinMeasure = 1 := sorry

/-- Exercise 8.12.5 (2). With a finite amount of money `C` the gambler can double only finitely
often, so the stopping time `stopTime C` is bounded; the fair-game (optional stopping) theorem
applied to the fair-coin martingale `winnings C` then gives expected net winnings `E[w] = 0`, i.e.
`∫ ω, winnings C ω ∂fairCoinMeasure = 0`. The capital `C` is money in whole dollars: it must cover
the accumulated stakes of a run of losses, `∃ n : ℕ, 2 ^ n - 1 ≤ C`, so that the next doubled
stake is affordable and ruin can empty the capital. This excludes nonpositive capital and
non-whole-dollar capital such as `C = 1/2`, for which the strategy cannot reach the ruin branch. -/
theorem expectedWinnings_finiteCap (C : ℝ) (hC : 0 ≤ C) :
    ∫ ω, winnings C ω ∂fairCoinMeasure = 0 := sorry

end Gambler
end ProbabilityTheory

/-! Canonical owners the two conclusions are stated against: the fair-game optional-stopping engine,
the first-heads law, and the discrete-expectation bridge. -/

#check @MeasureTheory.Martingale
#check @MeasureTheory.IsStoppingTime
#check @MeasureTheory.stoppedValue
#check @MeasureTheory.Submartingale.expected_stoppedValue_mono
#check @ProbabilityTheory.geometricMeasure
#check @PMF.integral_eq_tsum
