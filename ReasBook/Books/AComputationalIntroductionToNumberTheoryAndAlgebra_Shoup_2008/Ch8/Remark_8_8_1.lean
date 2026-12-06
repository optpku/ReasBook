/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_2

/- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 278.

 -/
#check (ProbabilityTheory.PMF.statisticalDistanceOfRandomVariables :
  ∀ {S Ω : Type} [Fintype S], PMF Ω → (Ω → S) → (Ω → S) → ℝ)
