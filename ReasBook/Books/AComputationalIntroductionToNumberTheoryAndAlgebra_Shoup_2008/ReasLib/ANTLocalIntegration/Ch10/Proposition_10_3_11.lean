/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_9_RunningTime
public import Mathlib.Tactic.Positivity

/-! Shoup, §10.3.2. Combine the first-iteration MR and trial-division estimates. -/

@[expose] public section

namespace Ch10

open Filter

theorem expectedFirstIterationTime_isBigO (k s : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hk : ∀ᶠ m : ℕ in atTop, 1 ≤ k m)
    (hs : ∀ᶠ m : ℕ in atTop, 2 ≤ s m ∧ s m ≤ (Nat.size m)^c) :
    Asymptotics.IsBigO atTop (fun m : ℕ ↦ expectedFirstIterationTime m (k m) (s m))
      (fun m : ℕ ↦ (Nat.size m : ℝ)^3 / (Nat.size (s m) : ℝ) +
        (k m : ℝ) * (Nat.size m : ℝ)^2 +
        (Nat.size m : ℝ) * (s m : ℝ) / (Nat.size (s m) : ℝ)^2) := by
  have h := (expectedMRTime_isBigO k s c hc hk hs).add_add
    (expectedTrialDivisionTime_isBigO s c hc hs)
  refine h.congr (fun _ ↦ rfl) (fun m ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

end Ch10
