/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import ReasLib.Optimization.LineSearch.Backtracking

universe u

-- Source/core/bridge triage:
-- * source-facing: a successful backtracking line-search step, consisting of a
--   backtracking trial-step sequence together with its first accepted index;
-- * core/canonical: `IsLeast` on the acceptance set of trial indices;
-- * bridge/view: the trial-point map `n ↦ x + α n • d`.

#check @_root_.IsBacktrackingStepSequence

/-- The predicate `IsBacktrackingStepSequence` is proposition-valued, hence
subsingleton. -/
instance isBacktrackingStepSequenceSubsingleton (α : ℕ → ℝ) :
    Subsingleton (IsBacktrackingStepSequence α) := inferInstance

#check @_root_.isBacktrackingStepSequence_iff

section

variable {E : Type u} [Add E] [SMul ℝ E]

#check @_root_.backtrackingTrialPoint

#check @_root_.backtrackingTrialPoint_apply

#check @_root_.IsBacktrackingLineSearchStep

/-- Backtracking line-search step witnesses are proposition-valued, hence subsingleton. -/
instance isBacktrackingLineSearchStepSubsingleton
    (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ) :
    Subsingleton (IsBacktrackingLineSearchStep acceptable x d α m) := inferInstance

#check @_root_.isBacktrackingLineSearchStep_iff

namespace IsLeast

/-- The least acceptable backtracking index satisfies the acceptability test at its
own trial point. -/
theorem backtrackingAccepts
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m : ℕ}
    (h :
      IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m) :
    acceptable (α m) (backtrackingTrialPoint x d α m) :=
  h.1

/-- No earlier index than the least acceptable backtracking index satisfies the same
acceptability test. -/
theorem not_backtrackingAccepts_of_lt
    {acceptable : ℝ → E → Prop} {x d : E} {α : ℕ → ℝ} {m n : ℕ}
    (h :
      IsLeast {k : ℕ | acceptable (α k) (backtrackingTrialPoint x d α k)} m)
    (hn : n < m) :
    ¬ acceptable (α n) (backtrackingTrialPoint x d α n) := by
  intro hAccepts
  exact Nat.not_lt_of_ge (h.2 hAccepts) hn

end IsLeast

/-- Unfolding the canonical least-index owner for backtracking line search recovers the
accepted trial together with the failure of every earlier trial. -/
theorem isLeast_backtrackingAccepts_iff
    (acceptable : ℝ → E → Prop) (x d : E) (α : ℕ → ℝ) (m : ℕ) :
    IsLeast {n : ℕ | acceptable (α n) (backtrackingTrialPoint x d α n)} m ↔
      acceptable (α m) (backtrackingTrialPoint x d α m) ∧
        ∀ n < m, ¬ acceptable (α n) (backtrackingTrialPoint x d α n) := by
  constructor
  · intro h
    exact ⟨h.backtrackingAccepts, fun n hn ↦ h.not_backtrackingAccepts_of_lt hn⟩
  · rintro ⟨hAccepts, hRejectedBefore⟩
    refine ⟨hAccepts, ?_⟩
    intro n hn
    exact le_of_not_gt (fun hnm ↦ hRejectedBefore n hnm hn)

namespace IsBacktrackingLineSearchStep

#check @_root_.IsBacktrackingLineSearchStep.acceptedStep_pos

#check @_root_.IsBacktrackingLineSearchStep.accepts

#check @_root_.IsBacktrackingLineSearchStep.not_accepts_of_lt

#check @_root_.IsBacktrackingLineSearchStep.le_of_accepts

#check @_root_.IsBacktrackingLineSearchStep.isLeastAcceptedIndex

end IsBacktrackingLineSearchStep

#check @_root_.isBacktrackingLineSearchStep_iff_accepts_rejects

attribute [instance] IsBacktrackingLineSearchStep.toIsBacktrackingStepSequence

end
