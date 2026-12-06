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


/-- Printed Example8.39. The constant coefficient is supplied by the input, reducing the key size. -/
def reducedKeyVectorHash {p ℓ : ℕ} (r : Fin ℓ → ZMod p)
    (s : ZMod p × (Fin ℓ → ZMod p)) : ZMod p := s.1 + ∑ i, r i * s.2 i

theorem reducedKeyVectorHash_universal (p ℓ : ℕ) [Fact p.Prime] (hℓ : 0 < ℓ) :
    HashFamily.IsAlmostUniversal (reducedKeyVectorHash (p := p) (ℓ := ℓ)) ((p : ℚ)⁻¹) := by sorry

/-- Inputs differing only in their constant coefficient always hash to different outputs. -/
theorem reducedKeyVectorHash_different_constants {p ℓ : ℕ} [Fact p.Prime]
    (a b : ZMod p) (hab : a ≠ b) (s : Fin ℓ → ZMod p) (r : Fin ℓ → ZMod p) :
    reducedKeyVectorHash r (a, s) ≠ reducedKeyVectorHash r (b, s) := by sorry

end AntStatements.Ch8
