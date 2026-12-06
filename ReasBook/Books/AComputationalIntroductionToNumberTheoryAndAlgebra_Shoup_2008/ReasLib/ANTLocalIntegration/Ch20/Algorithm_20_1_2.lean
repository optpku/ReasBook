/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20
def canonicalPolynomialOutput {F : Type*} [Semiring F] (out : FieldRAM.Output F) (f : F[X]) : Prop :=
  out.naturals=[] ∧ out.fields=polynomialCoefficients f
def uniformIrreducibleGenerator {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (bound : ℕ → ℕ) : Prop :=
  ∀ l : ℕ, 0 < l →
    RandomFieldRAM.LasVegasWithin code ⟨[l,Fintype.card F],[]⟩
      (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree=l ∧
        canonicalPolynomialOutput out f)
      (bound l) (bound l) ∧
    ∀ f : F[X], f.Monic → Irreducible f → f.natDegree=l →
      RandomFieldRAM.outputProbability code ⟨[l,Fintype.card F],[]⟩
        ⟨[],polynomialCoefficients f⟩ =
          1/(Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=l} : ℝ≥0∞)
theorem random_irreducible_polynomial_algorithm :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      uniformIrreducibleGenerator (F := F) code (fun l ↦ C*l^4*(Nat.size (Fintype.card F))) := by sorry
/-- The RIP contract, with the complete source operation charge. -/
def countedUniformIrreducibleGenerator {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (bound : ℕ → ℕ) : Prop :=
  uniformIrreducibleGenerator (F := F) code bound ∧
    ∀ l : ℕ, 0 < l →
      CountedRandomFieldRAM.expectedOperations code
        (⟨[l,Fintype.card F],[]⟩ : FieldRAM.Input F) ≤ bound l

theorem random_irreducible_polynomial_algorithm_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        countedUniformIrreducibleGenerator (F := F) code
          (fun l ↦ C*l^4*Nat.size (Fintype.card F)) := by sorry
end ANTLocal.Ch20
