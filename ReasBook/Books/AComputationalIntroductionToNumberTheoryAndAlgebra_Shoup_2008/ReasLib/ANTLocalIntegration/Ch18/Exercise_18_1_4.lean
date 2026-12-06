/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_4_Krylov
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM

@[expose] public section
open ANTLocal.Computation

theorem exercise_18_1_4_value {F : Type*} [Field F]
    (E : LinearRecurrence F) (initial : Fin E.order → F) (z : ℕ → F)
    (hz : E.sourceSatisfies z) (hinit : ∀ j : Fin E.order, z j.val = initial j) (n : ℕ) :
    Krylov.eval E initial n = z n :=
  sorry

theorem exercise_18_1_4_cost {F : Type*} [Field F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (E : LinearRecurrence F) (initial : Fin E.order → F) (n : ℕ), 0 < E.order →
        FieldRAM.ComputesWithWorkspace code
          ⟨[E.order,n], List.ofFn E.coeffs ++ List.ofFn initial⟩
          ⟨[], [Krylov.eval E initial n]⟩
          (C * bitLength n * E.order^2) (C * E.order) :=
  sorry
