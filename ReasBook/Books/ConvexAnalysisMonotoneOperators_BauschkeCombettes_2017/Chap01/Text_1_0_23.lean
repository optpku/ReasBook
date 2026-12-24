/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u v

variable (A : Type u) (X : Type v)

/- Text 1.0.23: once the directed-set structure on the index type is fixed in the ambient
context, a net in `X` indexed by `A` is formalized by the canonical function type `A → X`. The
textbook's nonemptiness assumption on `X` does not affect this underlying data. -/
#check A → X
