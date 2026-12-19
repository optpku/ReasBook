/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.ForwardBackward

open LineSearch.ForwardBackward

/- Forward–backward search generates stages `(α_k, h_k)` from the objective `φ`,
starting point `α0`, signed step `h0`, and multiplier `t`. Step 1 chooses the
initial orientation by comparing the objective at `α0` and `α0 + h0`.
The terminal bracket is the unordered closed interval between the previous
accepted point and the terminal trial point. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Algorithm_2_1_2.lean
Algorithm 2.1.2 certifies the output bracket as a search interval when its
generating points are nonnegative and a minimizer on the nonnegative ray lies
between them. The certificate applies at any positive stage with these facts. -/
#check (_root_.LineSearch.ForwardBackward.isSearchInterval_of_between :
  ∀ {φ : ℝ → ℝ} {α0 h0 t αStar : ℝ} {k : ℕ} (hk : 0 < k),
    IsMinOn φ (Set.Ici 0) αStar →
    (previousPoint φ α0 h0 t k hk ≤ αStar ∧ αStar ≤ trialPoint φ α0 h0 t k ∨
      trialPoint φ α0 h0 t k ≤ αStar ∧ αStar ≤ previousPoint φ α0 h0 t k hk) →
    0 ≤ previousPoint φ α0 h0 t k hk →
    0 ≤ trialPoint φ α0 h0 t k →
    LineSearch.IsSearchInterval φ αStar
      (lowerEndpoint φ α0 h0 t k hk) (upperEndpoint φ α0 h0 t k hk))

#check (_root_.LineSearch.ForwardBackward.isStart_iff :
  ∀ {φ : ℝ → ℝ} {α0 h0 α h : ℝ},
    IsStart φ α0 h0 α h ↔
      (φ (α0 + h0) < φ α0 ∧ α = α0 ∧ h = h0) ∨
        (φ α0 < φ (α0 + h0) ∧ α = α0 + h0 ∧ h = -h0))

#check (_root_.LineSearch.ForwardBackward.start_zero_of_ne :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ},
    φ (α0 + h0) ≠ φ α0 → IsStart φ α0 h0 (alpha φ α0 h0 t 0) (h φ α0 h0 t 0))

#check (_root_.LineSearch.ForwardBackward.alpha : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℕ → ℝ)
#check (_root_.LineSearch.ForwardBackward.h : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℕ → ℝ)
#check (_root_.LineSearch.ForwardBackward.trialPoint : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℕ → ℝ)

#check (_root_.LineSearch.ForwardBackward.alpha_succ_eq_trialPoint_of_strictDecrease :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ},
    φ (trialPoint φ α0 h0 t k) < φ (alpha φ α0 h0 t k) →
    alpha φ α0 h0 t (k + 1) = trialPoint φ α0 h0 t k)

#check (_root_.LineSearch.ForwardBackward.h_succ_eq_of_strictDecrease :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ},
    φ (trialPoint φ α0 h0 t k) < φ (alpha φ α0 h0 t k) →
    h φ α0 h0 t (k + 1) = t * h φ α0 h0 t k)

#check (_root_.LineSearch.ForwardBackward.alpha_succ_eq_of_terminalFailure :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ},
    φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k) →
    alpha φ α0 h0 t (k + 1) = alpha φ α0 h0 t k)

#check (_root_.LineSearch.ForwardBackward.h_succ_eq_of_terminalFailure :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ},
    φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k) →
    h φ α0 h0 t (k + 1) = h φ α0 h0 t k)

#check (_root_.LineSearch.ForwardBackward.isTerminalIndex_iff :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ},
    IsTerminalIndex φ α0 h0 t k ↔
      0 < k ∧
        (∀ j : ℕ, j < k → φ (trialPoint φ α0 h0 t j) < φ (alpha φ α0 h0 t j)) ∧
        φ (trialPoint φ α0 h0 t k) ≥ φ (alpha φ α0 h0 t k))

#check (_root_.LineSearch.ForwardBackward.previousPoint :
  (ℝ → ℝ) → ℝ → ℝ → ℝ → (k : ℕ) → 0 < k → ℝ)

#check (_root_.LineSearch.ForwardBackward.outputInterval :
  (ℝ → ℝ) → ℝ → ℝ → ℝ → (k : ℕ) → 0 < k → Set ℝ)

#check (_root_.LineSearch.ForwardBackward.outputInterval_eq_Icc :
  ∀ {φ : ℝ → ℝ} {α0 h0 t : ℝ} {k : ℕ} (hk : 0 < k),
    outputInterval φ α0 h0 t k hk =
      Set.Icc (lowerEndpoint φ α0 h0 t k hk) (upperEndpoint φ α0 h0 t k hk))
