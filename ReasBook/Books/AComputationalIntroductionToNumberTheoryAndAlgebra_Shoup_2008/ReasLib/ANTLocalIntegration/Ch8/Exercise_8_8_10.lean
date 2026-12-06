/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_8_4
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace ProbabilityTheory.Exercise_8_8_10

abbrev Sample := Bool
def uniform : PMF Sample := PMF.uniformOfFintype Sample

def first (ω : Sample) : Bool := ω
def second (ω : Sample) : Bool := !ω
def common (ω : Sample) : Bool := ω

abbrev lawXZ : PMF (Bool × Bool) := uniform.map (fun ω => (first ω, common ω))
abbrev lawYZ : PMF (Bool × Bool) := uniform.map (fun ω => (second ω, common ω))

/-- The two fair-bit marginals agree. Their joint laws with the common fair bit
have disjoint supports: equal coordinates in one, unequal coordinates in the other. -/
theorem statisticalDistance_lawXZ_lawYZ_eq_one :
    lawXZ.statisticalDistance lawYZ = 1 := by sorry

theorem statisticalDistance_marginal_eq_zero :
    (uniform.map first).statisticalDistance (uniform.map second) = 0 := by sorry

theorem statisticalDistance_map_prod_ne_marginal :
    lawXZ.statisticalDistance lawYZ ≠
      (uniform.map first).statisticalDistance (uniform.map second) := by sorry

end ProbabilityTheory.Exercise_8_8_10
