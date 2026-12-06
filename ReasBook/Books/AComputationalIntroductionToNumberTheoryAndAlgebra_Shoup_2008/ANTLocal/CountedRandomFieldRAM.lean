/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Assumption_19_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldOperationStatements

/-! Expected source field-operation cost. The actual Ch19 execution counter
charges both arithmetic and each independent uniform field draw. -/
@[expose] public section
namespace ANTLocal.Computation.CountedRandomFieldRAM
open scoped ENNReal
open ANTLocal.Ch19

noncomputable def expectedOperations {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) : ℝ≥0∞ :=
  ⨆ fuel : ℕ, ∑' s : FieldRAM.State F × ℕ,
    countedRandomRun code input fuel s * (totalFieldOperations s : ℝ≥0∞)

/-- Standard Las Vegas execution plus the bound on arithmetic and draws. -/
def LasVegasWithin {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (spec : FieldRAM.Output F → Prop) (bound : ℝ≥0∞) (space : ℕ) : Prop :=
  RandomFieldRAM.LasVegasWithin code input spec bound space ∧
    expectedOperations code input ≤ bound

/-- A bound on source arithmetic and draws without an additional space claim. -/
def Within {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (spec : FieldRAM.Output F → Prop) (bound : ℝ≥0∞) : Prop :=
  Statements.RandomWithin code input spec bound ∧ expectedOperations code input ≤ bound

theorem arithmetic_le_expectedOperations {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) :
    RandomFieldRAM.expectedFieldOps code input ≤ expectedOperations code input := by sorry

end ANTLocal.Computation.CountedRandomFieldRAM
