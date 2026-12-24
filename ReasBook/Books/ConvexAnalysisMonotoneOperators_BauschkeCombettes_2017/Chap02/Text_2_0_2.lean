/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

universe u

/- Text 2.0.2: for a Hilbert space `𝓗`, the identity operator is the canonical identity map
`id : 𝓗 → 𝓗`. -/
recall id

/-- The identity operator sends every element to itself. -/
theorem identity_operator_apply {𝓗 : Type u} (x : 𝓗) :
    id x = x := rfl
