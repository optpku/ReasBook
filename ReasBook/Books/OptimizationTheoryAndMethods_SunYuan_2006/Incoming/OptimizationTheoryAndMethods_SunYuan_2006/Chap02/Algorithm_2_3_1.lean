/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.GoldenSection

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Algorithm_2_3_1.lean
Chapter 2, Algorithm 2.3.1 records a terminated golden-section search run.
Step 3 takes the right branch when `phiLam k > phiMu k`, continuing if
`δ < b k - lam k` and otherwise returning `mu k`.
Step 4 takes the left branch when `phiLam k ≤ phiMu k`, continuing if
`δ < mu k - a k` and otherwise returning `lam k`. -/
#check (_root_.LineSearch.GoldenSectionRun : (ℝ → ℝ) → Type)

#check (_root_.LineSearch.GoldenSectionRun.RightCaseUpdate :
  (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) →
    ℕ → Prop)

#check (_root_.LineSearch.GoldenSectionRun.LeftCaseUpdate :
  (ℝ → ℝ) → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) →
    ℕ → Prop)

#check (_root_.LineSearch.GoldenSectionRun.RightCaseStop :
  ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → Prop)

#check (_root_.LineSearch.GoldenSectionRun.LeftCaseStop :
  ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℕ → Prop)

#check (_root_.LineSearch.GoldenSectionRun.stepMembership :
  ∀ {φ : ℝ → ℝ}, Membership ℕ (LineSearch.GoldenSectionRun φ))

#check (_root_.LineSearch.GoldenSectionRun.mem_stepIndices_iff :
  ∀ {φ : ℝ → ℝ} (A : LineSearch.GoldenSectionRun φ) (k : ℕ),
    (LineSearch.GoldenSectionRun.stepMembership (φ := φ)).mem A k ↔
      1 ≤ k ∧ k ≤ A.terminalIndex)

#check (_root_.LineSearch.GoldenSectionRun.searchInterval :
  ∀ {φ : ℝ → ℝ}, LineSearch.GoldenSectionRun φ → ℕ → Set ℝ)
