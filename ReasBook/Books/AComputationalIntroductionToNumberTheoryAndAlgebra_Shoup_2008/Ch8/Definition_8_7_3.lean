/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceAffineHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- The collision equation and its two source cases for a reduced-key vector family. -/
theorem reduced_vector_collision_cases (p ℓ : ℕ) [Fact p.Prime]
    (s t : Fin (ℓ + 1) → ZMod p) (hst : s ≠ t) :
    let ρ := sourceDifferenceForm p ℓ s t
    (∀ r, sourceReducedVector p ℓ r s = sourceReducedVector p ℓ r t ↔
      ρ r = -(t 0 - s 0)) ∧
    ((∀ i : Fin ℓ, t i.succ - s i.succ = 0) →
      Set.range ρ = {0} ∧ t 0 - s 0 ≠ 0 ∧
      (PMF.uniformOfFintype (Fin ℓ → ZMod p)).toMeasure.real
        {r | ρ r = -(t 0 - s 0)} = 0) ∧
    ((∃ i : Fin ℓ, t i.succ - s i.succ ≠ 0) →
      Function.Surjective ρ ∧
      (PMF.uniformOfFintype (Fin ℓ → ZMod p)).map ρ = PMF.uniformOfFintype (ZMod p) ∧
      (PMF.uniformOfFintype (Fin ℓ → ZMod p)).toMeasure.real
        {r | ρ r = -(t 0 - s 0)} = 1 / p) ∧
    (PMF.uniformOfFintype (Fin ℓ → ZMod p)).toMeasure.real
      {r | sourceReducedVector p ℓ r s = sourceReducedVector p ℓ r t} ≤ 1 / p := by sorry

end AntStatements.Ch8
