/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6_TrialDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_6_PrimeReciprocalLog

/-!
# Proposition 10.3.6: `κ(m, s) = O(s / (log s)²)`

Source (Shoup, §10.3, Proposition 10.3.6): as a simple consequence of Chebyshev's theorem (in
particular, see Exercise 5.3), the expected number `κ(m, s)` of trial divisions performed on a
random integer between `2` and `m` by the trial-division phase of Algorithm RP satisfies

`κ(m, s) = O(s / (log s)²)` (10.10),

where `O` is the implicit-constant asymptotic order of §3.2 along `s → ∞`.

The concrete cost datum `Ch10.kappaTrialDivision`, together with its source chain
`κ(m, s) = 1 + ∑_{i=2}^{r} σ(m, p_{i-1})`, is owned by the imported foundation module
`Ch10.Proposition_10_3_6_TrialDivision`, built on the rough count `Ch10.roughCount` of
`Ch10.Proposition_10_3_6_RoughCount`. The textbook's "see Exercise 5.3" step is exposed by the
imported bridge `Ch10.sumPrimeRecipLog_self_isTheta` in
`Ch10.Proposition_10_3_6_PrimeReciprocalLog`. This file holds only the labelled source-facing entry
(10.10) and its explicit-constant companion.
-/

@[expose] public section

open Filter

namespace Ch10

/-- Proposition 10.3.6: the expected number `κ(m, s)` of trial divisions performed on a random
integer between `2` and `m` by the trial-division phase of Algorithm RP against the primes `p ≤ s`
satisfies `κ(m, s) = O(s / (log s)²)`, i.e.
`(fun s ↦ kappaTrialDivision m ⌊s⌋₊) =O[atTop] (fun s ↦ s / log s ^ 2)`. The bound is uniform in the
input size `m`. The book's proof chain `κ(m, s) = 1 + ∑_{i=2}^{r} σ(m, p_{i-1})` is
`kappaTrialDivision_def` over `roughCount`, and the final step "see Exercise 5.3" is the imported
bridge `Ch10.sumPrimeRecipLog_self_isTheta`. -/
theorem kappaTrialDivision_isBigO (m : ℕ) :
    Asymptotics.IsBigO atTop (fun s : ℝ ↦ kappaTrialDivision m ⌊s⌋₊)
      (fun s : ℝ ↦ s / Real.log s ^ 2) :=
  sorry

/-- Proposition 10.3.6 in explicit-constant form: there is a positive real constant `C` with
`κ(m, s) ≤ C · s / (log s)²` for all sufficiently large `s`, the uniform-in-`m` numeric reading of
the implicit-constant estimate (10.10). -/
theorem kappaTrialDivision_isBigOWith (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun s : ℝ ↦ kappaTrialDivision m ⌊s⌋₊)
        (fun s : ℝ ↦ s / Real.log s ^ 2) :=
  sorry

-- Proposition 10.3.6 (Exercise 5.3 bridge): the self-factor order
-- `∑_{p ≤ s} 1 / log p = Θ(s / (log s)²)` in the proposition's bound variable `s`, the "see
-- Exercise 5.3" step of the source chain. Its canonical owner is `Asymptotics.IsTheta` /
-- `Asymptotics.IsBigO`; the statement is `Ch10.sumPrimeRecipLog_self_isTheta` (with the one-sided
-- half `Ch10.sumPrimeRecipLog_self_isBigO`) in the imported foundation module.
#check Ch10.sumPrimeRecipLog_self_isTheta

/-- Equation (10.10) in the joint range where the sieve cutoff is at
most a fixed power of the input bit length. -/
theorem mrs_meanTrialDivision_isBigO (s : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hs : ∀ᶠ m : ℕ in atTop, 2 ≤ s m)
    (hsmall : ∀ᶠ m : ℕ in atTop, s m ≤ (ANTLocal.IntRAM.bitLength m)^c) :
    Asymptotics.IsBigO atTop (fun m : ℕ => ANTLocal.RandomPrime.kappa m (s m))
      (fun m : ℕ => (s m : ℝ) / Real.log (s m)^2) :=
  ANT.Ch10.mean_trial_division_asymptotic s c hc hs hsmall

end Ch10
