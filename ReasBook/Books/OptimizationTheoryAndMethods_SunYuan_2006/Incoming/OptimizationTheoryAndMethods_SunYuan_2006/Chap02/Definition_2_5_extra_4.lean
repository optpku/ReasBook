/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.Backtracking

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_5_extra_4.lean
A successful backtracking line-search step consists of a trial-step sequence starting
at one, staying positive and strictly decreasing, together with its first acceptable
trial index. The trial point at index `n` is `x + α n • d`.
-/
#check (_root_.IsBacktrackingLineSearchStep :
  ∀ {E : Type u} [Add E] [SMul ℝ E], (ℝ → E → Prop) → E → E → (ℕ → ℝ) → ℕ → Prop)

#check (_root_.isBacktrackingStepSequence_iff :
  ∀ α : ℕ → ℝ, IsBacktrackingStepSequence α ↔
    α 0 = 1 ∧ (∀ n, 0 < α n) ∧ (∀ n, α (n + 1) < α n))

section

variable {E : Type u} [Add E] [SMul ℝ E]

#check (_root_.backtrackingTrialPoint_apply :
  ∀ (x d : E) (α : ℕ → ℝ) (n : ℕ), backtrackingTrialPoint x d α n = x + α n • d)

#check (_root_.isBacktrackingLineSearchStep_iff :
  ∀ (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ),
    IsBacktrackingLineSearchStep acceptable x d α m ↔
      IsBacktrackingStepSequence α ∧
        IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m)

#check (_root_.isBacktrackingLineSearchStep_iff_accepts_rejects :
  ∀ (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ),
    IsBacktrackingLineSearchStep acceptable x d α m ↔
      IsBacktrackingStepSequence α ∧
        acceptable (α m) (backtrackingTrialPoint x d α m) ∧
        ∀ n < m, ¬ acceptable (α n) (backtrackingTrialPoint x d α n))

#check (_root_.LineSearch.isLeast_backtrackingAccepts_iff :
  ∀ (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ),
    IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m ↔
      acceptable (α m) (backtrackingTrialPoint x d α m) ∧
        ∀ n < m, ¬ acceptable (α n) (backtrackingTrialPoint x d α n))

variable (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m n : ℕ)
variable (h : IsLeast {k : ℕ | acceptable (α k) (backtrackingTrialPoint x d α k)} m)
variable (hn : n < m)

/- The least acceptable index passes the test at its trial point. -/
#check (_root_.And.left h : acceptable (α m) (backtrackingTrialPoint x d α m))

/- No earlier index passes the same test at its trial point. -/
#check (_root_.Minimal.not_prop_of_lt
  (P := fun k : ℕ ↦ acceptable (α k) (backtrackingTrialPoint x d α k))
  (_root_.minimal_iff_isLeast.mpr h) hn :
  ¬ acceptable (α n) (backtrackingTrialPoint x d α n))

/- The sequence and successful-step certificates are propositions, hence subsingletons. -/
#check (inferInstance : Subsingleton (IsBacktrackingStepSequence α))
#check (inferInstance : Subsingleton (IsBacktrackingLineSearchStep acceptable x d α m))

end
