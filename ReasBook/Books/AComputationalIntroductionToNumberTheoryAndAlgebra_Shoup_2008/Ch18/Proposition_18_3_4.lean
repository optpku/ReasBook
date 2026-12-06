/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.MPProcessModel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPTailCount

@[expose] public section
open Polynomial
open scoped ENNReal
namespace ANTLocal.Ch18.MPProcess
theorem mp_tail_and_expectation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ell : ℕ) (s : ℕ → Fin ell → F) (hell : 0 < ell)
    (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    (∀ n : ℕ, 1 ≤ n → tailProbability s n ≤ 1/(Fintype.card F:ℝ≥0∞)^(n-1)) ∧
      expectedIterations s ≤ 1+(Fintype.card F:ℝ≥0∞)/((Fintype.card F:ℝ≥0∞)-1) ∧
      expectedIterations s ≤ 3 := by
  exact ⟨fun n hn ↦ tail_bound_actual s hphi hfull n hn, expectation_bounds_actual s hphi hfull⟩
end ANTLocal.Ch18.MPProcess
