/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch17.Example_17_4_1

/-- The rows of the Vandermonde system are the powers of each node. -/
theorem vandermonde_system_for_interpolant {F : Type*} [Field F]
    (k : ℕ) (x y : Fin k → F) (hx : Function.Injective x) :
    ∃! a : Fin k → F, ∀ i, (∑ j : Fin k, x i ^ j.val * a j)=y i := by sorry

theorem gaussian_interpolation {F : Type*} [Field F] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (k : ℕ) (x y : Fin k → F), Function.Injective x →
        ∃ (out : FieldRAM.Output F) (p : F[X]), polynomialOutput out p ∧
          p.degree < (k : WithBot ℕ) ∧ (∀ i, p.eval (x i)=y i) ∧
          FieldRAM.ComputesWithWorkspace code ⟨[k],List.ofFn x ++ List.ofFn y⟩ out
            (C*(k+1)^3) (C*(k+1)^2) := by sorry
end ANTLocal.Ch17.Example_17_4_1
