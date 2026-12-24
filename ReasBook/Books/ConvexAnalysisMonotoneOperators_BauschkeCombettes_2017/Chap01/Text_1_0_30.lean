/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open Filter

universe u

namespace Net

variable {A : Type u} [Nonempty A] [Preorder A] [IsDirectedOrder A]

/-- Text 1.0.30: for an `EReal`-valued net on a nonempty directed index set, the lower limit is
bounded above by the upper limit. -/
theorem liminf_le_limsup (ξ : A → EReal) :
    liminf ξ atTop ≤ limsup ξ atTop := by
  simpa using (Filter.liminf_le_limsup : liminf ξ atTop ≤ limsup ξ atTop)

end Net
