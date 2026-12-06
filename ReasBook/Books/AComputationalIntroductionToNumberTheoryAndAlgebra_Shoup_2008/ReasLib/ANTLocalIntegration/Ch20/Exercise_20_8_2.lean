/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldOperationStatements
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
/-! Yun's near-linear square-free decomposition bound is stated for
characteristic ZERO in the source. The finite-field adaptation is recorded
separately, with its characteristic-dependent root-extraction term, not with
an unsupported identical near-linear bound. -/
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.YunSquarefree
theorem characteristic_zero_near_linear :
    ∃ code : FieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ,
        ∀ (F : Type*) [Field F] [CharZero F], ∀ f : F[X],
          f.Monic → 0<f.natDegree → N≤f.natDegree →
            Statements.DeterministicWithin code (polynomialInput [] [f])
              (fun out => ∃ factors : List (F[X]×ℕ),
                ANTLocal.Ch20.factorizationOutput out factors ∧
                ANTLocal.Ch20.squarefreeDecomposition f factors)
              (C*Real.rpow f.natDegree (1+ε)) := by sorry
/-- The explicit supplementary finite-field bound is the preceding SFD
contract (Algorithm20.3.1). The Notes only assert adaptability, and do not
identify this numerical bound with a specific implementation of Yun's method. -/
theorem finite_field_adaptation :
    ∃ code : FieldRAM.Program, ∃ C : ℕ, 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ p w : ℕ, p.Prime → 0<w →
        Fintype.card F=p^w → ∀ f : F[X], f.Monic → 0<f.natDegree →
          Statements.DeterministicWithin code (polynomialInput [p,w] [f])
            (fun out => ∃ factors : List (F[X]×ℕ),
              ANTLocal.Ch20.factorizationOutput out factors ∧
              ANTLocal.Ch20.squarefreeDecomposition f factors)
            ((C*(f.natDegree^2+(f.natDegree*(w-1)*Nat.size p+p-1)/p):ℕ):ℝ) := by sorry
end ANTLocal.Ch20.YunSquarefree
