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


/-- Printed Example8.38. Reduce the canonical representative of a prime-field affine hash modulo m. -/
def reducedAffineHash {p m : ℕ} (r : ZMod p × (ZMod p)ˣ) (s : ZMod p) : ZMod m :=
  ((r.1 + (r.2 : ZMod p) * s).val : ZMod m)

theorem reducedAffineHash_universal (p m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    HashFamily.IsAlmostUniversal (reducedAffineHash (p := p) (m := m)) ((m : ℚ)⁻¹) := by sorry

end AntStatements.Ch8
