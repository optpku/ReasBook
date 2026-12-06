/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8


/-- Printed Example8.37. Affine linear hashing over a prime field. -/
def affineVectorHash {p ℓ : ℕ} (r : ZMod p × (Fin ℓ → ZMod p))
    (s : Fin ℓ → ZMod p) : ZMod p := r.1 + ∑ i, r.2 i * s i

theorem affineVectorHash_pairwiseIndependent (p ℓ : ℕ) [Fact p.Prime] (hℓ : 0 < ℓ) :
    HashFamily.IsPairwiseIndependent (affineVectorHash (p := p) (ℓ := ℓ)) := by sorry

end AntStatements.Ch8
