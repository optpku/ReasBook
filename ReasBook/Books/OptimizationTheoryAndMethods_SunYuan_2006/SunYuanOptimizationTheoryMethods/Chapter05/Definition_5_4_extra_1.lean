/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Topology.Sequences

/-! Subsequence convergence is shared with ReasLib. -/

open Filter

#check (@HasSubsequenceTendstoTo : ∀ {α : Type*} [TopologicalSpace α], (ℕ → α) → α → Prop)
#check (@hasSubsequenceTendstoTo_iff : ∀ {α : Type*} [TopologicalSpace α] (u : ℕ → α) (a : α),
  HasSubsequenceTendstoTo u a ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds a))
