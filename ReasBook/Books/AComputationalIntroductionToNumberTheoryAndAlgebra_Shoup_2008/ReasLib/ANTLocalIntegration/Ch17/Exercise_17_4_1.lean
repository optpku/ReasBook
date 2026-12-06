/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
theorem interpolation_algorithm {F : Type*} [Field F] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ (k : ℕ) (x y : Fin k → F), Function.Injective x →
        ∃ (out : Output F) (p : F[X]), polynomialOutput out p ∧
          p.degree < (k : WithBot ℕ) ∧ (∀ i, p.eval (x i)=y i) ∧
          (∀ q : F[X], q.degree < (k : WithBot ℕ) → (∀ i, q.eval (x i)=y i) → q=p) ∧
          ComputesWithWorkspace code ⟨[k],List.ofFn x ++ List.ofFn y⟩ out
            (C*(k+1)^2) (C*(k+1)^2) := by sorry
end ANTLocal.Ch17
