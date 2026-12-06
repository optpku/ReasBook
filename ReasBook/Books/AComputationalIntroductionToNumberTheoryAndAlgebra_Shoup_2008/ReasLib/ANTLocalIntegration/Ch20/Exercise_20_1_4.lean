/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation

open scoped ENNReal
namespace ANTLocal.Ch20
theorem uniform_irreducible_from_given_extension :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Irreducible f → 0 < f.natDegree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (fun out ↦ ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g.natDegree=f.natDegree ∧
            out.naturals=[] ∧ out.fields=polynomialCoefficients g)
          (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) ∧
        ∀ g : F[X], g.Monic → Irreducible g → g.natDegree=f.natDegree →
          RandomFieldRAM.outputProbability code (polynomialInput [Fintype.card F] [f])
            ⟨[],polynomialCoefficients g⟩=
              1/(Nat.card {h : F[X] // h.Monic ∧ Irreducible h ∧ h.natDegree=f.natDegree}:ℝ≥0∞) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem uniform_irreducible_from_given_extension_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Irreducible f → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (fun out ↦ ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g.natDegree=f.natDegree ∧
            out.naturals=[] ∧ out.fields=polynomialCoefficients g)
          (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) ∧
        ∀ g : F[X], g.Monic → Irreducible g → g.natDegree=f.natDegree →
          RandomFieldRAM.outputProbability code (polynomialInput [Fintype.card F] [f])
            ⟨[],polynomialCoefficients g⟩=
              1/(Nat.card {h : F[X] // h.Monic ∧ Irreducible h ∧ h.natDegree=f.natDegree}:ℝ≥0∞) := by sorry
end ANTLocal.Ch20
