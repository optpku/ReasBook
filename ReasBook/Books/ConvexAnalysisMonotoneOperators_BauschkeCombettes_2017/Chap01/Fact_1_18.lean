/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u v

/- Fact 1.18: the basis criterion for continuity is already the canonical mathlib theorem
`TopologicalSpace.IsTopologicalBasis.continuous_iff`. It states that a map between topological
spaces is continuous exactly when the preimage of every basis element of the codomain is open. -/
recall TopologicalSpace.IsTopologicalBasis.continuous_iff
    {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]
    {B : Set (Set β)} (hB : TopologicalSpace.IsTopologicalBasis B) {f : α → β} :
    Continuous f ↔ ∀ s ∈ B, IsOpen (f ⁻¹' s)
