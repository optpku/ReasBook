/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_12

open Filter Asymptotics
open scoped Asymptotics

@[expose] public section
namespace Ch10

/-- Equation (10.9) bounds the rough probability by the reciprocal of the
logarithm of the sieve cutoff, which may remain fixed as m increases. -/
theorem roughProbability_isBigO_of_polylog (s : ℕ → ℕ) {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hpos : ∀ᶠ m : ℕ in atTop, 2 ≤ s m)
    (hs : ∀ᶠ m : ℕ in atTop, (s m : ℝ) ≤ A * Real.log m ^ c) :
    (fun m : ℕ ↦ roughProbability m (s m)) =O[atTop]
      (fun m : ℕ ↦ 1 / Real.log (s m)) :=
  roughProbability_isBigO_log_comp_of_polylog s hA hc hpos hs

end Ch10

#check Ch10.mrs_randomPrime_expectedTime
