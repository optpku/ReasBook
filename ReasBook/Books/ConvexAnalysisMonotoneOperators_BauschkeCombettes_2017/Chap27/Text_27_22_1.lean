/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3

open scoped Pointwise

universe u

namespace ERealFunction

noncomputable section

-- The later Chapter 27 results use the canonical objective
-- `f + ε • g` directly, so this item stays recall-only rather than
-- introducing an extra wrapper name.

section Regularization

variable {H : Type u}

section

variable {f g : H → Set.Ioi (⊥ : EReal)}
variable (ε : PosReal)

/- Text 27.22.1: let `f ∈ Γ₀(H)` with `(Argmin f.asEReal).Nonempty`, let `g ∈ Γ₀(H)`, and let
`ε > 0`. The regularized problem is to minimize `(f + ε • g).asEReal`. The later Chapter 27
convergence statements impose the additional restriction `ε < 1` where needed. -/
#check Argmin (f + ε • g).asEReal

end

end Regularization

end

end ERealFunction
