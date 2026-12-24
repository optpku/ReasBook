/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap15.FenchelSameSpaceAttainment

open Set
open scoped Pointwise

universe u

namespace ERealFunction

section FenchelDuality

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Proof sketch: consume the shared same-space owner theorem directly, so the public proposition
-- keeps its statement while the actual owner lives upstream of both downstream adapters.
/-- Proposition 15 13: if `f, g ∈ Γ₀(H)` and
`0 ∈ sri (dom f - dom g)`, then the primal optimal value is the negative of the minimum of the
Fenchel dual objective `u ↦ f^*(-u) + g^*(u)`. -/
theorem exists_mem_argmin_fenchelDualObjective_eq_neg_primalOptimalValue_of_zero_mem_sri_sub_effectiveDomain
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hsri : (0 : H) ∈ sri (effectiveDomain f - effectiveDomain g)) :
    ∃ u ∈ Argmin (fenchelDualObjective f g),
      primalOptimalValue f g = -(fenchelDualObjective f g u) := by
  -- This proposition no longer owns the same-space attainment proof, so it
  -- stays a thin adapter and avoids importing the later composite-duality theorem file.
  simpa using
    exists_mem_argmin_fenchelDualObjective_eq_neg_primalOptimalValue_of_zero_mem_sri_sub_effectiveDomain_shared
      f g hf hg hsri

end FenchelDuality

end ERealFunction
