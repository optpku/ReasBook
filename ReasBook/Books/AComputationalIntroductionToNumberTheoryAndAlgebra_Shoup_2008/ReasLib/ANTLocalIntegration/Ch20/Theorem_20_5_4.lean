/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_Spec
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.DdfSweepOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.Complete
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20
/-- Dense basic arithmetic implementation of Cantor-Zassenhaus, including SFD.
The lower bound concerns this implementation and sufficiently large irreducible
inputs; it is not a lower bound on all factoring algorithms. -/
theorem cantor_zassenhaus_cost_and_tight_case :
    ∃ (code : RandomFieldRAM.Program) (C D threshold : ℕ), 0 < C ∧ 0 < D ∧ 2 ≤ threshold ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*f.natDegree^3*Nat.size (Fintype.card F))
          (C*(f.natDegree+1)^2) ∧
        (Irreducible f → threshold ≤ f.natDegree →
          ((f.natDegree:ℝ≥0∞)^3*(Nat.size (Fintype.card F):ℝ≥0∞))/(D:ℝ≥0∞) ≤
            RandomFieldRAM.expectedFieldOps code (polynomialInput [Fintype.card F] [f])) := by
  obtain ⟨P,C,D,t,c,d,ht,valid⟩ := CantorZassenhaus.complete_counted
  refine ⟨P,C,D,t,c,d,ht,?_⟩
  intro F _ _ f mf positive
  have cert := valid F f mf positive
  exact ⟨cert.1.1,cert.2⟩

/-- Includes the source charge of one field operation per random draw. -/
theorem cantor_zassenhaus_cost_and_tight_case_counted :
    ∃ (code : RandomFieldRAM.Program) (C D threshold : ℕ), 0 < C ∧ 0 < D ∧ 2 ≤ threshold ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*f.natDegree^3*Nat.size (Fintype.card F))
          (C*(f.natDegree+1)^2) ∧
        (Irreducible f → threshold ≤ f.natDegree →
          ((f.natDegree:ℝ≥0∞)^3*(Nat.size (Fintype.card F):ℝ≥0∞))/(D:ℝ≥0∞) ≤
            RandomFieldRAM.expectedFieldOps code (polynomialInput [Fintype.card F] [f])) := by
  exact CantorZassenhaus.complete_counted

open EdFComplexity
/-- For irreducible input every DDF round keeps the full degree until the
last gcd. Dense modular squaring in those rounds yields the tight cubic
operation count independently of any factor-splitting randomness. -/
theorem dense_ddf_irreducible_actual_lower :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F[X]]
        (D : DdfLoop F), Irreducible D.f →
        let q := Fintype.card F
        let ell := D.f.natDegree
        let input := polynomialInput [q] [D.f]
        let squares := (List.range ell).flatMap (fun j ↦
          modularPowerSquareInputs D.f (ddfRun q D j).h q)
        ddfLoopLength q D = ell ∧
        (∀ j < ell, (ddfRun q D j).f = D.f) ∧
        squares.length = ell*(Nat.size q-1) ∧
        ∃ (out : FieldRAM.Output F) (fuel ops space : ℕ),
          factorizationOutput out (ddfFactorList q D) ∧
          FieldRAM.Executes code input out fuel ops space ∧
          DenseSquareInstructions code input ell fuel squares ∧
          ell^3*(Nat.size q-1) ≤ ops ∧
          ops ≤ C*ell^3*Nat.size q := by
  exact DdfFullSweepLower.sweep_trace_lower

end ANTLocal.Ch20
