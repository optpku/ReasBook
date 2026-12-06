/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6_TrialDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6
public import Mathlib.NumberTheory.PrimeCounting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_1_1_Chebyshev

/-!
# Remark 10.3.10: the expected trial-division count `κ(m, s)` is at most `π(s)`

Source (Shoup, §10.3, Remark 10.3.10): the expected number `κ(m, s)` of trial divisions performed
on a random integer between `2` and `m` is estimated. In the worst case all primes up to `s` are
tried, so `κ(m, s) ≤ π(s) = O(s / log s)`, with the better bound `κ(m, s) = O(s / (log s)²)`
(10.10) following "as follows".

The concrete cost datum `Ch10.kappaTrialDivision` is owned by
`Ch10.Proposition_10_3_6_TrialDivision`, with source chain `κ(m, s) = 1 + ∑_{i=2}^{r} σ(m, p_{i-1})`
exposed by `Ch10.kappaTrialDivision_def`. The better bound (10.10) is owned by
`Ch10.Proposition_10_3_6`, which states it along `s → ∞` with the input length `m` regarded as
independent of `s`; the source restricts (10.9) to `s` not too large relative to `m`, and the paired
asymptotic `π(s) = O(s / log s)` in the remark is quoted only as an order statement there. Both
orders are therefore cited below via `#check` rather than re-asserted here.

-/

@[expose] public section

open scoped BigOperators
open Filter

namespace Ch10

-- Remark 10.3.10: Chebyshev's upper half `π(s) = O(s / log s)` is owned by Theorem 5.1.1.
#check Nat.primeCountingReal_isBigO_div_log

/-- Remark 10.3.10 (1): worst case, we divide by all primes up to `s`. The stopping-time count is
at most the number `r = card (primesLE s)` of primes up to `s`. -/
theorem kappaTrialDivision_le_primesLE_card (m s : ℕ) :
    kappaTrialDivision m s ≤ ((Nat.primesLE s).card : ℝ) :=
  sorry

/-- Remark 10.3.10 (2): `κ(m, s) ≤ π(s)`, where `π(s) = Nat.primeCountingReal s` counts the primes
up to `s`. -/
theorem kappaTrialDivision_le_primeCountingReal {m s : ℕ} (hm : 2 ≤ m) :
    kappaTrialDivision m s ≤ (Nat.primeCountingReal s : ℝ) :=
  sorry

-- Remark 10.3.10 (3): the quoted order `π(s) = O(s / log s)` (Chebyshev's upper half) is cited
-- from its canonical owner `Nat.primeCountingReal_isBigO_div_log`; it is not re-asserted here. This
-- order alone does not transport the pointwise bound `κ(m, s) ≤ π(s)` to `κ(m, s) = O(s / log s)`
-- uniformly in `m` (the pointwise difference need not be controlled), so no such new theorem is
-- introduced. See the `#check Nat.primeCountingReal_isBigO_div_log` above.

-- Remark 10.3.10, the source chain `κ(m, s) = 1 + ∑_{i=2}^{r} σ(m, p_{i-1})` with `q₁ = 1` and
-- `q_i = σ(m, p_{i-1})` is owned by the following unfolding (no `π` denominators).
#check Ch10.kappaTrialDivision_def

-- Remark 10.3.10, better bound (10.10): its canonical owner is Proposition 10.3.6, whose statement
-- `κ(m, s) = O(s / (log s)²)` already exists; it is quoted here rather than re-asserted.
#check Ch10.kappaTrialDivision_isBigO

end Ch10
