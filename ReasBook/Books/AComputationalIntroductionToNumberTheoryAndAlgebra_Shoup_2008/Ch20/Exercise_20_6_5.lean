/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.BerlekampLowerBound
/-! Printed Exercise20.11: f=(X^q-X)g with g monic irreducible of degree q,
ell=2q and r=q+1. Every one of the first log2(q)+1 rounds invokes M1 on a
block of degree at least q. Under one uniform positive local-cost constant,
the ACTUAL finite B2 caller's expected field operations are Omega(ell² lenell lenq).
All local charges are actual FieldRAM execution receipts. The prefix-to-caller
PMF coupling and expectation bridge are in ANTLocal.BerlekampLowerBound. -/
@[expose] public section
namespace ANTLocal.Ch20.B2LowerBoundExercise
open Polynomial ANTLocal.Computation
open scoped ENNReal
/-- A single finite caller and uniform c across all binary finite fields; a
basis is shown to exist, so the algorithmic input condition is nonvacuous. -/
theorem tight_input_family_actual_expected_cost (evaluator : FieldRAM.Program) (c : ℝ) (hc : 0<c)
    (hu : BerlekampLower.UniformLocalM1Assumption evaluator c) :
    ∃ caller : RandomFieldRAM.Program, BerlekampLower.FaithfulB2Caller evaluator caller ∧
      ∀ (F : Type*) [Field F] [Fintype F], ringChar F=2 →
        ∃ g : F[X], g.Monic ∧ Irreducible g ∧ g.natDegree=Fintype.card F ∧
          (BerlekampLower.familyPolynomial g).Monic ∧ Squarefree (BerlekampLower.familyPolynomial g) ∧
          (BerlekampLower.familyPolynomial g).natDegree=2*Fintype.card F ∧
          (∃ b : Fin (Fintype.card F+1) → F[X], Berlekamp.ValidBasis (BerlekampLower.familyPolynomial g) b) ∧
          ∀ b : Fin (Fintype.card F+1) → F[X], Berlekamp.ValidBasis (BerlekampLower.familyPolynomial g) b →
            ENNReal.ofReal ((c/8)*((BerlekampLower.familyPolynomial g).natDegree:ℝ)^2*
              Nat.size (BerlekampLower.familyPolynomial g).natDegree*Nat.size (Fintype.card F))≤
              RandomFieldRAM.expectedFieldOps caller
                (BerlekampLower.callerInput (BerlekampLower.familyPolynomial g) b) := by
  exact BerlekampLower.uniform_actual_expected_tight_family evaluator c hc hu
end ANTLocal.Ch20.B2LowerBoundExercise
