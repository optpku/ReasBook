/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceHashNotions

@[expose] public section
open MeasureTheory ProbabilityTheory

namespace AntStatements.Ch8

/-- Almost universality is a collision-probability bound for a genuinely uniform key. -/
theorem sourceAlmostUniversal_iff_uniform_collision {R S T : Type*}
    [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (hash : R → S → T) (ε : ℝ) :
    sourceAlmostUniversal hash ε ↔ ∀ s t, s ≠ t →
      (PMF.uniformOfFintype R).toMeasure.real {r | hash r s = hash r t} ≤ ε := by sorry

end AntStatements.Ch8
