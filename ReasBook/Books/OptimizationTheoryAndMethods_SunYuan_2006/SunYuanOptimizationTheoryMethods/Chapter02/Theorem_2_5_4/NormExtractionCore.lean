/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter

section Theorem254

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper for Chapter02 Theorem 2.5.4: if a vector sequence does not converge to `0`, then
some positive lower bound for its norms occurs frequently along the sequence. -/
lemma frequently_norm_ge_of_not_tendsto_zero
    (u : ℕ → E)
    (h_not : ¬ Tendsto u atTop (nhds (0 : E))) :
    ∃ ε > 0, ∃ᶠ k : ℕ in atTop, ε ≤ ‖u k‖ := by
  -- Rewrite failure of convergence in metric form and extract one persistent radius.
  rw [Metric.tendsto_atTop] at h_not
  push_neg at h_not
  rcases h_not with ⟨ε, hε, hfail⟩
  refine ⟨ε, hε, ?_⟩
  rw [frequently_atTop]
  intro N
  rcases hfail N with ⟨n, hnN, hn⟩
  refine ⟨n, hnN, ?_⟩
  simpa [dist_eq_norm] using hn

end Theorem254
