/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

universe u v

namespace ERealFunction

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Lemma 1.28: composing a lower semicontinuous extended-real-valued function with a continuous
map preserves lower semicontinuity. -/
theorem lowerSemicontinuous_comp {f : Y → EReal} {g : X → Y}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (f ∘ g) :=
  hf.comp hg

end ERealFunction
