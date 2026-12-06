/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Algorithm_15_5_1
/-! Batch smoothness tests by sieving are the same predicates as separate
trial divisions. The speed comparison is made precise in Proposition15.5.2;
the preceding density observation remains explicitly heuristic. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.BatchSmoothness
open ANTLocal.QuadraticSieve ANTLocal.SmoothRelations
def batchSmoothness (n y z : ℕ) : Fin z → Bool :=
  fun i => decide ((sieve n y z).getD i.val 0=1)
theorem batch_agrees_with_individual_tests (n y z : ℕ) (hn : 1<n) (i : Fin z) :
    batchSmoothness n y z i=true ↔ Smooth y (value n (i.val+1)) := by sorry
end ANTLocal.Ch15.BatchSmoothness
