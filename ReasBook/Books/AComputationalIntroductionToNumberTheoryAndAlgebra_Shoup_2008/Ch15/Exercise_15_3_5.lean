/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_5_ShiftedValue
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_5_AttemptLaws
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_5_Sample
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_3_1

/-!
# Exercise 15.3.5: shifted Stage-1 sampling with a shared `δ`

Shoup, §15.3 *An algorithm for factoring integers*. Relations (15.7) have the form
`αᵢ ^ 2 * δ = π₁ ^ eᵢ₁ ⋯ π_k ^ eᵢ_k` with a single `δ ∈ Zₙ*` in every relation. The source
describes the sampling:

* for the very first relation, sample `α₁` and `δ` uniformly in `Zₙ*` until
  `rep(α₁² δ)` is `y`-smooth;
* afterwards, sample only `αᵢ` uniformly in `Zₙ*` until `rep(αᵢ² δ)` is `y`-smooth, with the
  `δ` found in the first stage.

The tested value is `rep(α² δ) = shiftedSearchValue α δ = ((α : ZMod n) ^ 2 * (δ : ZMod n)).val`,
a natural number whose `y`-smoothness is the source criterion with prime factors at most `y`. "Repeatedly choose
until" is recorded both as the stop event of a single attempt and as the success-within-`m`
restart moment of `restartWithin`. The two source sentences are split into the sampling/stop
clause and the retry clause.
-/

public section

namespace Ch15

open ProbabilityTheory

/-- Exercise 15.3.5 (1): for the very first relation, `α₁` and `δ` are chosen independently and
uniformly in `Zₙ*`: `firstAttemptLaw n` is the bind/map of the two uniform unit laws. -/
theorem firstSampling_law (n y : ℕ) [NeZero n] :
    firstAttemptLaw n =
      (PMF.uniformOfFintype ((ZMod n)ˣ)).bind
        fun α ↦ (PMF.uniformOfFintype ((ZMod n)ˣ)).map fun δ ↦ (α, δ) := sorry

/-- Exercise 15.3.5 (2): a single drawn pair `(α₁, δ)` is an attempt that stops exactly when
`rep(α₁² δ) = shiftedSearchValue α₁ δ` is `y`-smooth. -/
theorem firstSampling_stops (n y : ℕ) [NeZero n] (a : (ZMod n)ˣ × (ZMod n)ˣ) :
    shiftedSmooth y a.1 a.2 ↔ AntStatements.Ch15.sourceSEFSmooth y (shiftedSearchValue a.1 a.2) := sorry

/-- Exercise 15.3.5 (3): the first relation is found by repeatedly choosing `α₁` and `δ` in
`Zₙ*` at random until `rep(α₁² δ)` is `y`-smooth, i.e. the probability `firstRestartLaw n y (m + 1)`
of stopping within `m + 1` independent uniform attempts satisfies
`firstSuccessMass n y + (1 - firstSuccessMass n y) * firstRestartLaw n y m`. -/
theorem firstSampling_retry (n y m : ℕ) [NeZero n] :
    firstRestartLaw n y (m + 1) =
      firstSuccessMass n y + (1 - firstSuccessMass n y) * firstRestartLaw n y m := sorry

/-- Exercise 15.3.5 (4): each subsequent relation `i > 1` chooses only `αᵢ` in `Zₙ*` at random —
the law `laterAttemptLaw n S.δ` is uniform on the units, independent of `α₁` and of the first
relation's `δ` drawing. -/
theorem laterSampling_law (n y k : ℕ) [NeZero n] (S : ShiftedSample n k) :
    laterAttemptLaw n S.δ = PMF.uniformOfFintype ((ZMod n)ˣ) := sorry

/-- Exercise 15.3.5 (5): a later attempt stops exactly when
`rep(αᵢ² δ) = shiftedSearchValue (S.alphaLater i) S.δ` is `y`-smooth, where `δ` is the same value
`S.δ` that was used in the first relation. -/
theorem laterSampling_stops (n y k : ℕ) [NeZero n] (S : ShiftedSample n k) (i : Fin k) :
    S.laterStops y i ↔ AntStatements.Ch15.sourceSEFSmooth y (shiftedSearchValue (S.alphaLater i) S.δ) := sorry

/-- Exercise 15.3.5 (6): for `i > 1`, `αᵢ` alone is redrawn until `rep(αᵢ² δ)` is `y`-smooth with
the first relation's `δ` held fixed, i.e. the probability `laterRestartLaw n y S.δ (m + 1)` of
stopping within `m + 1` independent later attempts satisfies
`laterSuccessMass n y S.δ + (1 - laterSuccessMass n y S.δ) * laterRestartLaw n y S.δ m`. -/
theorem laterSampling_retry (n y m k : ℕ) [NeZero n] (S : ShiftedSample n k) :
    laterRestartLaw n y S.δ (m + 1) =
      laterSuccessMass n y S.δ + (1 - laterSuccessMass n y S.δ) * laterRestartLaw n y S.δ m :=
  sorry

/-- The exact executed stage-one law records the first accepted shift and all subsequent retries. -/
alias sef_shifted_sampling_actual_program := AntStatements.Ch15.sef_stage_one_actual_program

end Ch15

end
