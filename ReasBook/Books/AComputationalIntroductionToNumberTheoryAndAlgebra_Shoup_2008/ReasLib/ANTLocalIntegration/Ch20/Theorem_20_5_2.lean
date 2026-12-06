/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EDFOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Factorization

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.Theorem_20_5_2

theorem equal_degree_factorization_char_two :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ringChar F = 2 →
      ∀ (f : F[X]) (k : ℕ), f.Monic → Squarefree f → 0 < f.natDegree → 0 < k →
        (∀ r : F[X], Irreducible r → r ∣ f → r.natDegree=k) →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
          (fun out ↦ ∃ factors : List (F[X] × ℕ),
            ANTLocal.Ch20.factorizationOutput out factors ∧
            (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
            factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f)
          (C*k*f.natDegree^2*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by
  refine ⟨EDFMachine.factorTape, 256, by decide, ?_⟩
  intro F _ _ hchar f k hm hs hp hk each
  exact (EDFMachine.factorTape_correct hchar f k hm hs hp hk each).1

/-- Includes the source charge of one field operation per random draw. -/
theorem equal_degree_factorization_char_two_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ringChar F = 2 →
      ∀ (f : F[X]) (k : ℕ), f.Monic → Squarefree f → 0 < f.natDegree → 0 < k →
        (∀ r : F[X], Irreducible r → r ∣ f → r.natDegree=k) →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
          (fun out ↦ ∃ factors : List (F[X] × ℕ),
            ANTLocal.Ch20.factorizationOutput out factors ∧
            (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ z.1.natDegree=k ∧ z.2=1) ∧
            factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map Prod.fst).prod=f)
          (C*k*f.natDegree^2*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by
  refine ⟨EDFMachine.factorTape, 256, by decide, ?_⟩
  intro F _ _ hchar f k hm hs hp hk each
  exact (EDFMachine.factorTape_correct hchar f k hm hs hp hk each)

end ANTLocal.Ch20.Theorem_20_5_2
end
