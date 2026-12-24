/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/- Text 1.0.69: for an operator `T : X → X`, the textbook fixed point set `Fix T` is the
canonical mathlib set `Function.fixedPoints T`. -/
recall Function.fixedPoints {α : Type u} (T : α → α) : Set α

/- Companion recall: membership in `Function.fixedPoints T` is exactly the textbook condition
`T x = x`. -/
recall Function.mem_fixedPoints_iff {α : Type u} {T : α → α} {x : α} :
    x ∈ Function.fixedPoints T ↔ T x = x
