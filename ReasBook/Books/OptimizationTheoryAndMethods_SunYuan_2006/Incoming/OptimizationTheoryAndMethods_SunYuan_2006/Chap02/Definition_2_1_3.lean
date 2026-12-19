/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Order.Unimodal

-- Semantic recall: `lean_leansearch` surfaced `StrictAntiOn` and `StrictMonoOn`
-- as the canonical mathlib predicates for strict monotonicity on intervals, so
-- this item packages the textbook's unimodality terminology around that API.

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_1_3.lean
Chapter02 Definition 2.1.3. Unimodality on a closed interval. -/
#check (@_root_.unimodalOn : ∀ {α : Type u} {β : Type v} [Preorder α] [Preorder β],
  (φ : α → β) → (a b : α) → Prop)

#check (@_root_.unimodalOn.exists_turningPoint :
  ∀ {α : Type u} {β : Type v} [Preorder α] [Preorder β] {φ : α → β} {a b : α},
    unimodalOn φ a b →
      ∃ αStar ∈ Set.Icc a b,
        StrictAntiOn φ (Set.Icc a αStar) ∧
          StrictMonoOn φ (Set.Icc αStar b))

#check (@_root_.unimodalOn_iff :
  ∀ {α : Type u} {β : Type v} [Preorder α] [Preorder β] {φ : α → β} {a b : α},
    unimodalOn φ a b ↔
      ∃ αStar ∈ Set.Icc a b,
        StrictAntiOn φ (Set.Icc a αStar) ∧
          StrictMonoOn φ (Set.Icc αStar b))
