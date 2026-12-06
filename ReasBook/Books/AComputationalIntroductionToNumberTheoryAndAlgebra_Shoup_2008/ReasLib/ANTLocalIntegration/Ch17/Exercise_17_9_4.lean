/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
theorem product_tree {R : Type*} [CommRing R] [Nontrivial R]
    (M : ℕ → ℝ) (hM : ANTLocal.IntRAM.WellBehaved M) (hmul : MultiplicationBound R M) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (k : ℕ) (f : Fin k → R[X]), 0 < k →
        (∀ i, 0 < (f i).natDegree) →
        ∃ out : FieldRAM.Output R, polynomialOutput out (∏ i, f i) ∧
          OperationsWithin code (polynomialInput [k] (List.ofFn f)) out
            (C*M ((∑ i, (f i).natDegree)+1)*Nat.size k) := by sorry
theorem equal_length_product_tree {R : Type*} [CommRing R] [Nontrivial R]
    (alpha beta : ℝ) (ha : 0 < alpha) (hb : 1 < beta)
    (hmul : MultiplicationBound R (fun l ↦ alpha*(l:ℝ)^beta)) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (k d : ℕ) (f : Fin k → R[X]), 0 < k → 0 < d →
        (∀ i, (f i).natDegree=d) →
        ∃ out : FieldRAM.Output R, polynomialOutput out (∏ i, f i) ∧
          OperationsWithin code (polynomialInput [k] (List.ofFn f)) out
            (C*alpha*((k*d+1:ℕ):ℝ)^beta) := by sorry
end ANTLocal.Ch17.Fast
