/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Lemma_15_3_2
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace AntStatements.Ch15

/-- The augmented last coordinate1 forces an even number of selected relations,
so the delta correction has an integral half exponent. -/
theorem sef_modified_stage_two_algebra {G : Type*} [CommGroup G]
    (k : ℕ) (π : Fin k → G) (δ : G) (alphas : Fin (k+2) → G)
    (rows : Fin (k+2) → Fin k → ℤ)
    (hrelations : ∀ i, (alphas i)^2 * δ = ∏ j, (π j)^(rows i j)) :
    let augmented := fun i => Fin.snoc (rows i) (1 : ℤ)
    let J := sourceSEFKernelWitness (k+2) (k+1) augmented
    let alpha := ∏ i ∈ J, alphas i
    let beta := (∏ j, (π j)^((∑ i ∈ J, rows i j)/2)) * δ^(-((J.card : ℤ)/2))
    J.Nonempty ∧ Even J.card ∧ (∀ j, Even (∑ i ∈ J, rows i j)) ∧
      alpha^2 * δ^J.card = ∏ j, (π j)^(∑ i ∈ J, rows i j) ∧
      alpha^2 = beta^2 ∧ (alpha/beta)^2 = 1 := by sorry

/-- Full finite-program implementation, first-relation delta bias and later fixed-delta relations are owned
by the actual source trace/output laws and their checked machine construction. -/
alias sef_source_algorithm_actual_program := sef_total_actual_program

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.



































-/
