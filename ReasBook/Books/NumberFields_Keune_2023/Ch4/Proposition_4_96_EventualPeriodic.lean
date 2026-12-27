/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import NumberFields_Keune_2023.Ch4.Theorem_4_102_ContinuedFraction
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

noncomputable section

namespace ContinuedFraction

def IsEventuallyPeriodic (a : ℕ → ℤ) : Prop :=
  ∃ N : ℕ, IsPurelyPeriodic fun k ↦ a (k + N)

def HasEventuallyPeriodicExpansion (x : ℝ) : Prop := IsEventuallyPeriodic (digits x)

/-- The defining criterion of `ContinuedFraction.IsEventuallyPeriodic`, stated without the
intermediate concept: a digit sequence is eventually periodic exactly when some tail is purely
periodic, `∃ N n, 0 < n ∧ Function.Periodic (fun k ↦ a (k + N)) n`. -/
theorem isEventuallyPeriodic_iff (a : ℕ → ℤ) :
    IsEventuallyPeriodic a ↔ ∃ N n, 0 < n ∧ Function.Periodic (fun k ↦ a (k + N)) n := Iff.rfl

/-- The defining criterion of `ContinuedFraction.HasEventuallyPeriodicExpansion`: the expansion of
`x` is repeating exactly when some tail of its digit sequence has a positive period,
`∃ N n, 0 < n ∧ Function.Periodic (fun k ↦ digits x (k + N)) n`. -/
theorem hasEventuallyPeriodicExpansion_iff (x : ℝ) :
    HasEventuallyPeriodicExpansion x ↔
      ∃ N n, 0 < n ∧ Function.Periodic (fun k ↦ digits x (k + N)) n := Iff.rfl

theorem IsPurelyPeriodic.eventually {a : ℕ → ℤ} (h : IsPurelyPeriodic a) :
    IsEventuallyPeriodic a := by
  exact ⟨0, by simpa only [Nat.add_zero] using h⟩

theorem IsEventuallyPeriodic.step {a : ℕ → ℤ} (h : IsEventuallyPeriodic a) :
    IsEventuallyPeriodic fun k ↦ a (k + 1) := by
  obtain ⟨N,p,hp,ha⟩ := h
  refine ⟨N,p,hp,fun j ↦ ?_⟩
  change a (j+p+N+1) = a (j+N+1)
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha (j+1)

/-- A purely repeating expansion is repeating, with preperiod `0`. This is the number-level
form of `ContinuedFraction.IsPurelyPeriodic.eventually`. -/
theorem HasPurelyPeriodicExpansion.eventually {x : ℝ} (h : HasPurelyPeriodicExpansion x) :
    HasEventuallyPeriodicExpansion x := IsPurelyPeriodic.eventually h

theorem HasEventuallyPeriodicExpansion.step {x : ℝ} (h : HasEventuallyPeriodicExpansion x) :
    HasEventuallyPeriodicExpansion (Real.gaussMap x) := by
  change IsEventuallyPeriodic (digits (Real.gaussMap x))
  rw [show digits (Real.gaussMap x) = fun k ↦ digits x (k+1) from funext (digits_step x)]
  exact IsEventuallyPeriodic.step h

theorem hasEventuallyPeriodicExpansion_iff_exists_hasPurelyPeriodicExpansion (x : ℝ) :
    HasEventuallyPeriodicExpansion x ↔
      ∃ N : ℕ, HasPurelyPeriodicExpansion ((Real.gaussMap^[N]) x) := by
  have hd (N : ℕ) : digits ((Real.gaussMap^[N]) x)=fun k ↦ digits x (k+N) := by
    funext k
    simp only [digits,← Function.iterate_add_apply]
  change (∃ N, IsPurelyPeriodic (fun k ↦ digits x (k+N))) ↔
    (∃ N, IsPurelyPeriodic (digits ((Real.gaussMap^[N]) x)))
  simp_rw [hd]

end ContinuedFraction
