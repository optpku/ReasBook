/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_2

/-!
# Remark 8.8.3: pair-law notation

Remark 8.8.3. The notation `Δ[X, Z; Y, Z]` is shorthand for `Δ[(X, Z); (Y, Z)]`: it is the
statistical distance of the laws of the pairs `(X, Z)` and `(Y, Z)`, i.e. of the two pair laws
`ω ↦ (X ω, Z ω)` and `ω ↦ (Y ω, Z ω)` under the ambient law `p`. The canonical owner is
`PMF.statisticalDistanceOfRandomVariables` applied to the paired variables; no new definition or
abbreviation is introduced.
-/

open ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω S T : Type u}

/-- Remark 8.8.3: the shorthand `Δ[X, Z; Y, Z]` for the random variables `X Y : Ω → S` and
`Z : Ω → T` under the law `p : PMF Ω` means the statistical distance `Δ[(X, Z); (Y, Z)]` of the
paired variables `ω ↦ (X ω, Z ω)` and `ω ↦ (Y ω, Z ω)`, i.e. the law-level statistical distance
`PMF.statisticalDistance` of the pushed-forward pair laws `p.map (fun ω ↦ (X ω, Z ω))` and
`p.map (fun ω ↦ (Y ω, Z ω))`. -/
theorem statisticalDistanceOfRandomVariables_pair [Fintype S] [Fintype T] (p : PMF Ω)
    (X Y : Ω → S) (Z : Ω → T) :
    p.statisticalDistanceOfRandomVariables (fun ω ↦ (X ω, Z ω)) (fun ω ↦ (Y ω, Z ω)) =
      (p.map (fun ω ↦ (X ω, Z ω))).statisticalDistance
        (p.map (fun ω ↦ (Y ω, Z ω))) :=
  sorry

end PMF

end ProbabilityTheory

end
