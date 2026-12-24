/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_48

universe u

namespace ERealFunction

section DifferentiabilityAndContinuity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))

/- Proposition 17.50 (1): this is Proposition 17.48 (2) specialized to `hf.2 :
ConvexOn f (effectiveDomain f)`. -/
#check mem_interior_effectiveDomain_of_convexOn_of_gateauxDifferentiableAt

-- Proof sketch: Corollary 8.39 identifies the points where the finite real representative of a
-- convex lower semicontinuous function is continuous with `interior (effectiveDomain f)`. Since
-- membership in `Γ₀(H)` packages lower semicontinuity and convexity on the effective domain, this
-- yields continuity on the whole interior.
/-- Proposition 17.50 (2): every function in `Γ₀(H)` is continuous on the interior of its
effective domain. -/
theorem continuousOn_toReal_interior_effectiveDomain_of_mem_gammaZero
    (hf : f ∈ Γ₀(H))
    :
    ContinuousOn (fun y ↦ (f y : EReal).toReal) (interior (effectiveDomain f)) := by
  intro x hx
  rcases continuousPoint_of_mem_interior_effectiveDomain_of_mem_gammaZero hf hx with
    ⟨_, _, _, hcont⟩
  exact hcont.continuousWithinAt

end DifferentiabilityAndContinuity

end ERealFunction
