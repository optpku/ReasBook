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


/-- Printed Example8.41. Modular reduction of a uniform n-element input is close to uniform modulo m. -/
theorem uniform_reduction_distance (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ≤ n) :
    let p := PMF.uniformOfFintype (Fin m)
    let q := (PMF.uniformOfFintype (Fin n)).map (fun x => Fin.ofNat m x.val)
    p.statisticalDistance q < (m : ℝ) / n := by sorry

end AntStatements.Ch8
