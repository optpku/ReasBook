/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Topology.Sequences

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Definition_5_4_extra_1.lean
A sequence `u` has a subsequence converging to `a` when there is a strictly monotone
extraction `φ` such that `u ∘ φ → a`. -/
#check (_root_.HasSubsequenceTendstoTo :
  ∀ {α : Type u} [TopologicalSpace α], (ℕ → α) → α → Prop)

/- Source-semantic expansion of `HasSubsequenceTendstoTo u a`. -/
#check (_root_.hasSubsequenceTendstoTo_iff :
  ∀ {α : Type u} [TopologicalSpace α] (u : ℕ → α) (a : α),
    HasSubsequenceTendstoTo u a ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds a))
