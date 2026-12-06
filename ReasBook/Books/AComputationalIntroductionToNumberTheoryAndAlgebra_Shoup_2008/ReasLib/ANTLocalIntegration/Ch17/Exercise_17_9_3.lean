/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Assumption_17_9_1

@[expose] public section

open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch17.Fast

/-- The polynomial product tree has the bounds of Exercises 3.46–3.47.
Unit leading coefficients and positive degrees give the polynomial
counterpart of the integer inputs greater than one. -/
theorem exercise_17_9_3_divideAndConquer_cost {R : Type*} [CommRing R] [Nontrivial R]
    (M : ℕ → ℝ) (hM : Ch17.Assumption_17_9_1.MultiplicationAssumption R M) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧ ∀ (k : ℕ) (f : Fin k → R[X]), 0<k →
      (∀ i, 0 < (f i).natDegree ∧ IsUnit (f i).leadingCoeff) →
      let p := ∏ i, f i
      ∃ out : FieldRAM.Output R, polynomialOutput out p ∧
        OperationsWithin code (polynomialInput [k] (List.ofFn f)) out
          (C*M (p.natDegree+1)*Nat.size k) := by sorry

theorem exercise_17_9_3_equalLength_cost {R : Type*} [CommRing R] [Nontrivial R]
    (α β : ℝ) (hα : 0<α) (hβ : 1<β)
    (hM : MultiplicationBound R (fun l => α*(l:ℝ)^β)) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧ ∀ (k d : ℕ) (f : Fin k → R[X]),
      0<k → 0<d → (∀ i, (f i).natDegree=d ∧ IsUnit (f i).leadingCoeff) →
      let p := ∏ i, f i
      ∃ out : FieldRAM.Output R, polynomialOutput out p ∧
        OperationsWithin code (polynomialInput [k] (List.ofFn f)) out
          (C*α*((p.natDegree+1:ℕ):ℝ)^β) := by sorry

end ANTLocal.Ch17.Fast
