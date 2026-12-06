/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
theorem polynomial_crt_algorithm {F : Type*} [Field F] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ (k : ℕ) (f g : Fin k → F[X]),
        Pairwise (fun i j ↦ IsCoprime (f i) (f j)) →
        (∀ i, 0 < (f i).natDegree ∧ (g i).degree < (f i).degree) →
        ∃ (out : Output F) (p : F[X]), polynomialOutput out p ∧
          p.degree < (∏ i, f i).degree ∧ (∀ i, f i ∣ p-g i) ∧
          (∀ q : F[X], q.degree < (∏ i, f i).degree → (∀ i, f i ∣ q-g i) → q=p) ∧
          ComputesWithWorkspace code
            (polynomialInput [k] (List.ofFn f ++ List.ofFn g)) out
            (C*((∏ i, f i).natDegree+1)^2) (C*((∏ i, f i).natDegree+1)^2) := by sorry
end ANTLocal.Ch17
