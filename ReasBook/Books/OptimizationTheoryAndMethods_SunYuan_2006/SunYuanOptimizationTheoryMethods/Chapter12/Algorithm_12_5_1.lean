/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import ReasLib.Optimization.LineSearch.Watchdog
import Mathlib.Tactic.Recall

section

variable {n : ℕ}

/-- The ambient space `ℝ^n` used by the watchdog method. -/
abbrev WatchdogPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

local notation "Point" => WatchdogPoint n

-- Semantic recall: `lean_leansearch` did not surface a canonical mathlib owner for the SQP
-- watchdog loop in this item. Nearby Chapter 12 algorithm files package such methods as
-- explicit iterate, line-search, and update data, so this file follows the same owner shape.

#check @_root_.WatchdogLineSearchType

/-- Step 3 selects the relaxed line search exactly when the source criterion `(12.5.6)` holds,
and otherwise selects the standard line search. -/
noncomputable def watchdogNextLineSearchType
    (relaxedCriterion : Prop) : WatchdogLineSearchType := by
  classical
  exact if relaxedCriterion then .relaxed else .standard

/-- If the Step-3 relaxed criterion holds, then the next line-search type is `relaxed`. -/
theorem watchdogNextLineSearchType_eq_relaxed
    {relaxedCriterion : Prop} (hrelaxed : relaxedCriterion) :
    watchdogNextLineSearchType relaxedCriterion = WatchdogLineSearchType.relaxed := by
  classical
  simp [watchdogNextLineSearchType, hrelaxed]

/-- If the Step-3 relaxed criterion fails, then the next line-search type is `standard`. -/
theorem watchdogNextLineSearchType_eq_standard
    {relaxedCriterion : Prop} (hstandard : ¬ relaxedCriterion) :
    watchdogNextLineSearchType relaxedCriterion = WatchdogLineSearchType.standard := by
  classical
  simp [watchdogNextLineSearchType, hstandard]

/-- The Step-2 trial point obtained from the current iterate `x`, direction `d`, and accepted
step size `α` is `x + α d`. -/
def watchdogTrialPoint
    (x d : Point) (α : ℝ) : Point :=
  x + α • d

/-- Unfolding `watchdogTrialPoint x d α` gives the Step-2 formula `x + α d`. -/
theorem watchdogTrialPoint_eq
    (x d : Point) (α : ℝ) :
    watchdogTrialPoint x d α = x + α • d := rfl

/-- Step 4 updates the watchdog index `l` to `k + 1` exactly when the trial point improves the
penalty value `Pσ`; otherwise the current index `l` is kept. -/
noncomputable def watchdogCandidateIndex
    (penaltyFunction : Point → ℝ) (iterate : ℕ → Point)
    (l k : ℕ) (trialPoint : Point) : ℕ :=
  if penaltyFunction trialPoint ≤ penaltyFunction (iterate l) then k + 1 else l

/-- Unfolding `watchdogCandidateIndex penaltyFunction iterate l k trialPoint` gives the Step-4
watchdog-index update rule. -/
theorem watchdogCandidateIndex_eq
    (penaltyFunction : Point → ℝ) (iterate : ℕ → Point)
    (l k : ℕ) (trialPoint : Point) :
    watchdogCandidateIndex penaltyFunction iterate l k trialPoint =
      if penaltyFunction trialPoint ≤ penaltyFunction (iterate l) then k + 1 else l := rfl

/-- Step 5 keeps the trial point when the watchdog window has not expired and otherwise resets
`x_(k + 1)` to the stored watchdog iterate `x_l`. -/
def watchdogNextIterate
    (iterate : ℕ → Point) (trialPoint : Point)
    (candidateIndex watchdogWindow k : ℕ) : Point :=
  if k < candidateIndex + watchdogWindow then trialPoint else iterate candidateIndex

/-- Unfolding `watchdogNextIterate iterate trialPoint candidateIndex watchdogWindow k` gives the
Step-5 iterate update rule. -/
theorem watchdogNextIterate_eq
    (iterate : ℕ → Point) (trialPoint : Point)
    (candidateIndex watchdogWindow k : ℕ) :
    watchdogNextIterate iterate trialPoint candidateIndex watchdogWindow k =
      if k < candidateIndex + watchdogWindow then trialPoint else iterate candidateIndex := rfl

/-- Step 5 keeps the updated watchdog index from Step 4 when the watchdog window has not
expired and otherwise resets `l` to `k + 1`. -/
def watchdogNextIndex
    (candidateIndex watchdogWindow k : ℕ) : ℕ :=
  if k < candidateIndex + watchdogWindow then candidateIndex else k + 1

/-- Unfolding `watchdogNextIndex candidateIndex watchdogWindow k` gives the Step-5
watchdog-index update rule. -/
theorem watchdogNextIndex_eq
    (candidateIndex watchdogWindow k : ℕ) :
    watchdogNextIndex candidateIndex watchdogWindow k =
      if k < candidateIndex + watchdogWindow then candidateIndex else k + 1 := rfl

#check @_root_.WatchdogMethod

namespace WatchdogMethod

/-- A `WatchdogMethod` coerces to its recorded iterate sequence `k ↦ x_k`. -/
instance : CoeFun (WatchdogMethod n) (fun _ ↦ ℕ → Point) where
  coe method := method.iterate

#check @_root_.WatchdogMethod.trialPointAt

#check @_root_.WatchdogMethod.storedIterateAt

#check @_root_.WatchdogMethod.lineSearchAcceptedAt

#check @_root_.WatchdogMethod.terminatedAt

recall _root_.WatchdogMethod.trialPointAt_eq (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.trialPointAt k =
      watchdogTrialPoint (method.iterate k) (method.direction k) (method.stepSize k)

recall _root_.WatchdogMethod.storedIterateAt_eq (method : WatchdogMethod n) (k : ℕ) :
    method.storedIterateAt k = method.iterate (method.watchdogIndex k)

#check @_root_.WatchdogMethod.lineSearchAcceptedAt_iff

#check @_root_.WatchdogMethod.lineSearchAt

recall _root_.WatchdogMethod.lineSearchType_succ_eq (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.lineSearchType (k + 1) =
      watchdogNextLineSearchType (method.relaxedCriterion k)

#check @_root_.WatchdogMethod.lineSearchType_succ_eq_relaxed

#check @_root_.WatchdogMethod.lineSearchType_succ_eq_standard

recall _root_.WatchdogMethod.candidateWatchdogIndexAt_eq (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.candidateWatchdogIndex k =
      watchdogCandidateIndex
        method.penaltyFunction
        method.iterate
        (method.watchdogIndex k)
        k
        (method.trialPointAt k)

#check @_root_.WatchdogMethod.candidateWatchdogIndexAt_eq_ite

#check @_root_.WatchdogMethod.candidateWatchdogIndex_eq_succ_of_penalty_le

#check @_root_.WatchdogMethod.candidateWatchdogIndex_eq_watchdogIndex_of_not_penalty_le

/-- If `k ≥ 1`, the final iterate update after Step 5 is given by the watchdog acceptance or
reset rule. -/
theorem iterate_succ_eq_watchdogNextIterate
    (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.iterate (k + 1) =
      watchdogNextIterate
        method.iterate
        (method.trialPointAt k)
        (method.candidateWatchdogIndex k)
        method.watchdogWindow
        k :=
  method.iterate_succ_eq k hk

recall _root_.WatchdogMethod.iterate_succ_eq_ite (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k) :
    method.iterate (k + 1) =
      if k < method.candidateWatchdogIndex k + method.watchdogWindow then
        method.trialPointAt k
      else
        method.iterate (method.candidateWatchdogIndex k)

recall _root_.WatchdogMethod.iterate_succ_eq_trialPointAt_of_lt_watchdogWindow (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hwindow : k < method.candidateWatchdogIndex k + method.watchdogWindow) :
    method.iterate (k + 1) = method.trialPointAt k

#check @_root_.WatchdogMethod.watchdogIndex_succ_eq_ite

#check @_root_.WatchdogMethod.watchdogIndex_succ_eq_candidateWatchdogIndex_of_lt_watchdogWindow

recall _root_.WatchdogMethod.iterate_succ_eq_iterate_candidateWatchdogIndex_of_not_lt_watchdogWindow (method : WatchdogMethod n) (k : ℕ) (hk : 1 ≤ k)
    (hwindow : ¬ k < method.candidateWatchdogIndex k + method.watchdogWindow) :
    method.iterate (k + 1) = method.iterate (method.candidateWatchdogIndex k)

#check @_root_.WatchdogMethod.watchdogIndex_succ_eq_succ_of_not_lt_watchdogWindow

#check @_root_.WatchdogMethod.terminatedAt_iff

end WatchdogMethod

end
