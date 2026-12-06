/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.ToLin
@[expose] public section
open scoped ENNReal
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch18
noncomputable def matrixFields {F : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : List F :=
  (List.ofFn fun i ↦ List.ofFn fun j ↦ A i j).flatten
def MatrixMultiplicationBound (F : Type*) [Field F] (omega : ℝ) : Prop :=
  ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), 0 < n →
      ∃ out : FieldRAM.Output F, out.naturals=[] ∧ out.fields=matrixFields (A*B) ∧
        ANTLocal.Ch17.Fast.OperationsWithin code ⟨[n],matrixFields A ++ matrixFields B⟩ out
          (C*(n:ℝ)^omega)
def ExpectedArithmeticWithin {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (spec : FieldRAM.Output F → Prop) (ops : ℝ≥0∞) : Prop :=
  (⨆ fuel : ℕ, RandomFieldRAM.doneProbability code input fuel)=1 ∧
    (∀ fuel state, state ∈ (RandomFieldRAM.run code input fuel).support →
      state.status=.done → spec (FieldRAM.readOutput state)) ∧
    RandomFieldRAM.expectedFieldOps code input ≤ ops
theorem fast_matrix_minpoly {F : Type*} [Field F] [Fintype F]
    (omega : ℝ) (hw : 2 ≤ omega) (hmul : MatrixMultiplicationBound F omega) :
    ∃ (code : RandomFieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        ExpectedArithmeticWithin code (polynomialInput [] [f,a])
          (fun out ↦ out.naturals=[] ∧
            out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (ENNReal.ofReal (C*(f.natDegree:ℝ)^((omega+1)/2))) := by sorry
theorem available_matrix_exponent {F : Type*} [Field F] :
    ∃ omega : ℝ, 2 ≤ omega ∧ (omega+1)/2 < (17/10:ℝ) ∧
      MatrixMultiplicationBound F omega := by sorry
end ANTLocal.Ch18
