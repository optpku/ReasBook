/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- Independent uniform birthdays exhibit the two threshold estimates and the23-person example. -/
theorem birthday_thresholds (m n : ℕ) [NeZero m] :
    let μ := (PMF.uniformOfFintype (Fin n → Fin m)).toMeasure
    let collision := {f : Fin n → Fin m | ¬ Function.Injective f}
    ((n : ℝ) * (n - 1) ≤ m → μ.real collision ≤ 1 / 2) ∧
    ((2 * Real.log 2) * m ≤ (n : ℝ) * (n - 1) → 1 / 2 ≤ μ.real collision) := by sorry

theorem twenty_three_birthdays :
    1 / 2 < (PMF.uniformOfFintype (Fin 23 → Fin 365)).toMeasure.real
      {f | ¬ Function.Injective f} := by sorry

/-- The uniform distribution minimizes collision probability among all birthday distributions. -/
theorem nonuniform_birthdays_increase_collisions (m n : ℕ) [NeZero m]
    (p : PMF (Fin m)) :
    let joint : PMF (Fin n → Fin m) := PMF.ofFintype (fun f => ∏ i, p (f i)) (by sorry)
    (PMF.uniformOfFintype (Fin n → Fin m)).toMeasure.real {f | ¬ Function.Injective f} ≤
      joint.toMeasure.real {f | ¬ Function.Injective f} := by sorry

end AntStatements.Ch8
