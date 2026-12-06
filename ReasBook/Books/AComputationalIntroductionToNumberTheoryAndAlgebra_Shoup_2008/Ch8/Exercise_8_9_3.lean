/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceHashNotions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- Reducing the extracted output modulo the desired smaller alphabet gives the stated additive error. -/
theorem reduced_extracted_output_distance {R S : Type*} [Fintype R] [Nonempty R] [Fintype S]
    (m m' : ℕ) [NeZero m] [NeZero m'] (hm : m' < m)
    (hash : R → S → Fin m) (p : PMF S) (α β : ℝ) (hα : 0 ≤ α)
    (hsource : sourceCollisionProbability p ≤ β)
    (hhash : sourceAlmostUniversal hash ((1 + α) / m)) :
    ((independentHashLaw hash p).map
      (fun o => (o.1, Fin.ofNat m' o.2.val))).statisticalDistance
      (PMF.uniformOfFintype (R × Fin m')) ≤
        (1 / 2) * Real.sqrt ((m : ℝ) * β + α) + (m' : ℝ) / m := by sorry

end AntStatements.Ch8
