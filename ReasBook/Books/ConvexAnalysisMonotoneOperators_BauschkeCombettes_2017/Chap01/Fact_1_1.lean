/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u

/-- Fact 1.1 (Zorn's lemma): if every chain in a preorder has an upper bound, then there exists
a maximal element. -/
theorem fact_1_1 {α : Type u} [Preorder α]
    (h : ∀ c : Set α, IsChain (fun a b : α ↦ a ≤ b) c → BddAbove c) :
    ∃ m : α, IsMax m :=
  zorn_le h
