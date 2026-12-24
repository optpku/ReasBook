/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/-
Text 1.0.68: a subset of a topological space, and hence in particular of a Hausdorff space, is
called a `G_δ` set when it is a countable intersection of open sets, formalized by the canonical
predicate `IsGδ`.
-/
recall IsGδ {X : Type u} [TopologicalSpace X] (s : Set X) : Prop

/- Companion recall: a set is `G_δ` exactly when it can be written as the intersection of a
sequence of open sets. -/
recall isGδ_iff_eq_iInter_nat {X : Type u} [TopologicalSpace X] {s : Set X} :
    IsGδ s ↔ ∃ (f : ℕ → Set X), (∀ n, IsOpen (f n)) ∧ s = ⋂ n, f n
