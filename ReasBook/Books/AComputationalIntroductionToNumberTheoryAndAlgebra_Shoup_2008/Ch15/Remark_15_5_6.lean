/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieveProgram
/-! Optimizing max(A/µ+µ,3µ) gives µ=sqrt(A/2), hence the dense QS
constant 3/(2sqrt2), about1.061. These are conditional heuristic algorithm
bounds; the elementary optimization itself is unconditional. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.QSOptimization
open ANTLocal.QuadraticSieve ANTLocal.QuadraticSieveProgram ANTLocal.SmoothRelations
open ANTLocal.RandomIntRAM
theorem optimize_dense (A : ℝ) (hA : 0<A) :
    (∀ μ : ℝ, 0<μ → 3*Real.sqrt (A/2) ≤ max (A/μ+μ) (3*μ)) ∧
      max (A/Real.sqrt (A/2)+Real.sqrt (A/2)) (3*Real.sqrt (A/2))=
        3*Real.sqrt (A/2) := by sorry
theorem conditional_dense_qs
    (hDensity : RelationDensityHeuristic chosenY (fun n => selectedZ n (chosenY n))) :
    ∃ code : RandomIntRAM.Program, Implements code ∧
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
        (∀ p∈primeBase (chosenY n), Nat.Coprime p n) →
        expectedTime code noOracles [(n:ℤ),(chosenY n:ℤ),(selectedZ n (chosenY n):ℤ)] ≤
          ENNReal.ofReal (Real.exp ((3/(2*Real.sqrt 2)+ε)*subexpScale n)) := by sorry
end ANTLocal.Ch15.QSOptimization
