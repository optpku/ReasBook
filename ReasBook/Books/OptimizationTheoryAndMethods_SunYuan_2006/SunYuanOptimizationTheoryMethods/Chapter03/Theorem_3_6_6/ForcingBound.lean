/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Data.Real.Basic

public section

/-- A forcing sequence is bounded by `η` when every term lies in the interval `[0, η]`. -/
def HasInexactNewtonForcingBound (ηSeq : ℕ → ℝ) (η : ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ ηSeq k) ∧ ∀ k : ℕ, ηSeq k ≤ η

/-- Unfolding formula for `HasInexactNewtonForcingBound`. -/
theorem hasInexactNewtonForcingBound_iff (ηSeq : ℕ → ℝ) (η : ℝ) :
    HasInexactNewtonForcingBound ηSeq η ↔
      (∀ k : ℕ, 0 ≤ ηSeq k) ∧ ∀ k : ℕ, ηSeq k ≤ η :=
  Iff.rfl

namespace HasInexactNewtonForcingBound

/-- A forcing-bound hypothesis gives nonnegativity of each forcing term. -/
theorem nonneg {ηSeq : ℕ → ℝ} {η : ℝ} (h : HasInexactNewtonForcingBound ηSeq η) (k : ℕ) :
    0 ≤ ηSeq k :=
  h.1 k

/-- A forcing-bound hypothesis gives the uniform upper bound `ηSeq k ≤ η`. -/
theorem le {ηSeq : ℕ → ℝ} {η : ℝ} (h : HasInexactNewtonForcingBound ηSeq η) (k : ℕ) :
    ηSeq k ≤ η :=
  h.2 k

end HasInexactNewtonForcingBound
