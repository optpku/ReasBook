/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20.Exercise_20_5_3
theorem expected_partition_work_quadratic (r : ℕ) (hr : 2 ≤ r) :
    EDFPartitions.expectedWork r ≤ 8*(r:ℝ≥0∞)^2 := EDFPartitions.expected_work_quadratic r hr
theorem field_cost_from_actual_partition_work :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k → 2 ≤ f.natDegree/k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            ((C:ℝ≥0∞)*EDFPartitions.expectedWork (f.natDegree/k)*(k:ℝ≥0∞)^3*
              (Nat.size (Fintype.card F):ℝ≥0∞)) (C*(f.natDegree+1)^2) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem field_cost_from_actual_partition_work_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k → 2 ≤ f.natDegree/k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            ((C:ℝ≥0∞)*EDFPartitions.expectedWork (f.natDegree/k)*(k:ℝ≥0∞)^3*
              (Nat.size (Fintype.card F):ℝ≥0∞)) (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20.Exercise_20_5_3
