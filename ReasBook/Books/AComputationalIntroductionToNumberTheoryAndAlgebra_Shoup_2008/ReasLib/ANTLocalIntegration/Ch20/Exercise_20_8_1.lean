/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldOperationStatements
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_2
/-! Ben-Or's average-case analysis and RIP with fast polynomial arithmetic:
expected O(ell^(2+o(1)) len(q)) FIELD operations. This is not a bit-time claim.
The generation-and-test output remains uniform among monic irreducibles of
the requested degree. Historical attribution and the source's caveat about
the original analysis are retained here, rather than asserted as mathematics. -/
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20.FastRIP
theorem fast_random_irreducible_generation :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ,
        ∀ (F : Type*) [Field F] [Fintype F], ∀ ell : ℕ, N≤ell → 0<ell →
          Statements.RandomWithin code ⟨[ell,Fintype.card F],[]⟩
            (fun out => ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree=ell ∧
              ANTLocal.Ch20.canonicalPolynomialOutput out f)
            (ENNReal.ofReal (C*Real.rpow ell (2+ε)*Nat.size (Fintype.card F))) ∧
          ∀ f : F[X], f.Monic → Irreducible f → f.natDegree=ell →
            RandomFieldRAM.outputProbability code ⟨[ell,Fintype.card F],[]⟩
              ⟨[],polynomialCoefficients f⟩=
                (Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=ell}:ℝ≥0∞)⁻¹ := by
  sorry

/-- Total operation count includes uniform draws. -/
theorem fast_random_irreducible_generation_counted :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ,
        ∀ (F : Type*) [Field F] [Fintype F], ∀ ell : ℕ, N≤ell → 0<ell →
          CountedRandomFieldRAM.Within code ⟨[ell,Fintype.card F],[]⟩
            (fun out => ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree=ell ∧
              ANTLocal.Ch20.canonicalPolynomialOutput out f)
            (ENNReal.ofReal (C*Real.rpow ell (2+ε)*Nat.size (Fintype.card F))) ∧
          ∀ f : F[X], f.Monic → Irreducible f → f.natDegree=ell →
            RandomFieldRAM.outputProbability code ⟨[ell,Fintype.card F],[]⟩
              ⟨[],polynomialCoefficients f⟩=
                (Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=ell}:ℝ≥0∞)⁻¹ := by
  sorry
end ANTLocal.Ch20.FastRIP
