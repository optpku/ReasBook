/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Series.Dissipation

open Filter

-- Semantic recall: `lean_leansearch` did not expose a canonical ready-made mathlib theorem for
-- this perturbed scalar recurrence, so the source-faithful convergence statement is recorded
-- directly on real sequences indexed by `ℕ`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Lemma_5_4_18.lean
This is the standard `ℕ`-indexed reindexing of the textbook sequence starting at `k = 1`. -/
#check (_root_.Real.exists_tendsto_of_summable_affine_error :
  ∀ {φ δ : ℕ → ℝ},
    (∀ k, 0 ≤ φ k) →
    (∀ k, 0 ≤ δ k) →
    (∀ k, φ (k + 1) ≤ (1 + δ k) * φ k + δ k) →
    Summable δ →
    ∃ l : ℝ, Tendsto φ atTop (nhds l))
