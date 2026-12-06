/-
Authors: Yankun Wang
-/

module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! The source paragraph qualifies the preceding optimization: only the
derived upper-bound expression is minimized, not the actual expected cost.
Its precise mathematical content is the upper-bound minimization below;
the following failure-probability result is recorded in Theorem 15.2.1. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLUpperBound
theorem minimizing_derived_bound (A : ℝ) (hA : 0<A) :
    (∀ μ : ℝ, 0<μ → 2*Real.sqrt (2*A) ≤ max (A/μ+2*μ) (3*μ)) ∧
      max (A/Real.sqrt (A/2)+2*Real.sqrt (A/2)) (3*Real.sqrt (A/2))=
        2*Real.sqrt (2*A) := by sorry
end ANTLocal.Ch15.SEDLUpperBound
