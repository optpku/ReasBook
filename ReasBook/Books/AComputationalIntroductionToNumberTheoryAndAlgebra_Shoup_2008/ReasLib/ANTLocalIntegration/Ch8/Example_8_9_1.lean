/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

/-- Printed Example8.42. A160-bit source-entropy guarantee yields49-bit statistical-distance accuracy. -/
theorem leftover_bits_1000_to_64 {R : Type*} [Fintype R] [Nonempty R]
    (hash : R → (Fin 1000 → Bool) → (Fin 64 → Bool))
    (hhash : HashFamily.IsAlmostUniversal hash ((2 : ℚ) ^ 64)⁻¹)
    (S : Finset (Fin 1000 → Bool)) (hS : S.Nonempty) (hcard : 2 ^ 160 ≤ S.card) :
    let p := PMF.uniformOfFinset S hS
    let q := independentHashLaw hash p
    sourceCollisionProbability p ≤ ((2 : ℝ) ^ 160)⁻¹ ∧
    (∀ x, (p x).toReal ≤ ((2 : ℝ) ^ 160)⁻¹) ∧
    q.statisticalDistance (PMF.uniformOfFintype (R × (Fin 64 → Bool))) ≤ ((2 : ℝ) ^ 49)⁻¹ ∧
    (q.map Prod.snd).statisticalDistance (PMF.uniformOfFintype (Fin 64 → Bool)) ≤
      ((2 : ℝ) ^ 49)⁻¹ := by sorry

end AntStatements.Ch8
