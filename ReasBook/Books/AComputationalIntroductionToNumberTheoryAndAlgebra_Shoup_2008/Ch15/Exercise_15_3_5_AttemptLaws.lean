/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_5_ShiftedValue
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

/-!
# Exercise 15.3.5 (foundation): the attempt laws and the restart law

Shoup, §15.3 *An algorithm for factoring integers*.

* The first attempt draws `α₁` and `δ` independently and uniformly in `Zₙ*`.
* A later attempt draws only `αᵢ` uniformly in `Zₙ*`, with `δ` fixed at the value found in the
  first stage.
* An attempt stops when `rep(α² δ)` is `y`-smooth. "Repeatedly choose until" is the restart
  (geometric) law `restartWithin p m`: the probability of success in at most `m` independent
  tries, each succeeding with probability `p`.
-/

public section

namespace Ch15

open ProbabilityTheory

/-- The uniform first-attempt law: `α₁` and `δ` are drawn independently and uniformly from `Zₙ*`. -/
noncomputable def firstAttemptLaw (n : ℕ) [NeZero n] : PMF ((ZMod n)ˣ × (ZMod n)ˣ) :=
  (PMF.uniformOfFintype ((ZMod n)ˣ)).bind fun α ↦
    (PMF.uniformOfFintype ((ZMod n)ˣ)).map fun δ ↦ (α, δ)

/-- The uniform later-attempt law at a fixed shift: only `αᵢ` is chosen uniformly in `Zₙ*`. -/
noncomputable def laterAttemptLaw (n : ℕ) [NeZero n] (_δ : (ZMod n)ˣ) : PMF ((ZMod n)ˣ) :=
  PMF.uniformOfFintype ((ZMod n)ˣ)

/-- The probability that one first attempt `(α₁, δ)` — both drawn uniformly from `Zₙ*` — stops,
i.e. has `rep(α₁² δ)` `y`-smooth. -/
noncomputable def firstSuccessMass (n : ℕ) [NeZero n] (y : ℕ) : ENNReal := by
  classical
  exact ∑ a : ((ZMod n)ˣ × (ZMod n)ˣ),
    firstAttemptLaw n a *
      if shiftedSmooth y a.1 a.2 then (1 : ENNReal) else 0

/-- The probability that `rep(αᵢ² δ)` is `y`-smooth when `αᵢ` is drawn uniformly from `Zₙ*` and
`δ` is fixed: the common success probability of every later attempt. -/
noncomputable def laterSuccessMass (n : ℕ) [NeZero n] (y : ℕ) (δ : (ZMod n)ˣ) : ENNReal := by
  classical
  exact ∑ α : ((ZMod n)ˣ),
    laterAttemptLaw n δ α *
      if shiftedSmooth y α δ then (1 : ENNReal) else 0

/-- The probability of succeeding within `m` independent attempts, each succeeding with
probability `p`; a failure leads to a retry. -/
noncomputable def restartWithin (p : ENNReal) : ℕ → ENNReal
  | 0 => 0
  | m + 1 => p + (1 - p) * restartWithin p m

/-- Unfolding companion for `restartWithin` at a successor: one attempt, then a restart. -/
theorem restartWithin_succ (p : ENNReal) (m : ℕ) :
    restartWithin p (m + 1) = p + (1 - p) * restartWithin p m := sorry

/-- The first-stage restart law: `α₁` and `δ` are redrawn uniformly until `rep(α₁² δ)` is
`y`-smooth; `firstRestartLaw n y m` is the probability of stopping within `m` attempts. -/
noncomputable def firstRestartLaw (n : ℕ) [NeZero n] (y m : ℕ) : ENNReal :=
  restartWithin (firstSuccessMass n y) m

/-- The later-stage restart law at the shift `δ`: only `αᵢ` is redrawn uniformly, with `δ` fixed,
until `rep(αᵢ² δ)` is `y`-smooth. -/
noncomputable def laterRestartLaw (n : ℕ) [NeZero n] (y : ℕ) (δ : (ZMod n)ˣ) (m : ℕ) : ENNReal :=
  restartWithin (laterSuccessMass n y δ) m

end Ch15

end
