/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_3
import ReasLib.Order.Unimodal

-- Semantic recall: `lean_leansearch` surfaced `StrictAntiOn` and `StrictMonoOn`
-- as the canonical mathlib interval-monotonicity predicates behind the
-- shared owner `unimodalOn` from `Chapter02 Definition 2.1.3`.

open Set

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Theorem_2_1_5.lean
Chapter02 Theorem 2.1.5 (1). Assume `φ` is unimodal on `Icc a b`.
Let `α₁, α₂ ∈ Icc a b` satisfy `α₁ < α₂` and `φ α₁ ≤ φ α₂`. Then
`Icc a α₂` is a unimodal interval related to `φ`. -/
#check (@_root_.unimodalOn.left_of_apply_le :
  ∀ {α : Type u} {β : Type v} [LinearOrder α] [Preorder β] {φ : α → β} {a b α₁ α₂ : α},
    (h : unimodalOn φ a b) →
    (hα₁ : α₁ ∈ Icc a b) → (hα₂ : α₂ ∈ Icc a b) →
    (hα : α₁ < α₂) → (hφ : φ α₁ ≤ φ α₂) →
    unimodalOn φ a α₂)

/- Chapter02 Theorem 2.1.5 (2). Assume `φ` is unimodal on `Icc a b`.
Let `α₁, α₂ ∈ Icc a b` satisfy `α₁ < α₂` and `φ α₁ ≥ φ α₂`. Then
`Icc α₁ b` is a unimodal interval related to `φ`. -/
#check (@_root_.unimodalOn.right_of_apply_ge :
  ∀ {α : Type u} {β : Type v} [LinearOrder α] [Preorder β] {φ : α → β} {a b α₁ α₂ : α},
    (h : unimodalOn φ a b) →
    (hα₁ : α₁ ∈ Icc a b) → (hα₂ : α₂ ∈ Icc a b) →
    (hα : α₁ < α₂) → (hφ : φ α₁ ≥ φ α₂) →
    unimodalOn φ α₁ b)
