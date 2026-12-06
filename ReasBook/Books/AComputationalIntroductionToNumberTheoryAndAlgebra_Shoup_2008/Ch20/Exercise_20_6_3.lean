/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.BerlekampLowerBound
/-! Source remark after Theorem20.11: the len(r) term is genuinely tight for
an actual B2 implementation under the explicit per-M1 arithmetic-cost premise,
as made precise in the following exercise. This is not a claim that every
optimized factoring algorithm must pay this cost. -/
@[expose] public section
namespace ANTLocal.Ch20.B2TightnessRemark
open Polynomial ANTLocal.Computation
open scoped ENNReal
/-- A single finite caller and uniform c across all binary finite fields; a
basis is shown to exist, so the algorithmic input condition is nonvacuous. -/
theorem logarithmic_factor_is_actual_expected_cost (evaluator : FieldRAM.Program) (c : ℝ) (hc : 0<c)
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
end ANTLocal.Ch20.B2TightnessRemark
