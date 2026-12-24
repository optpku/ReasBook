/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31

open InnerProductSpace
open scoped InnerProductSpace

universe u

namespace ERealFunction

section DifferentiabilityOfConvexFunctions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- Proof sketch: Fermat's rule identifies global minimizers with zeros of the subdifferential.
-- The Gâteaux gradient is always a subgradient, and every subgradient equals `gradf` unless
-- `gradf = 0`; so `0 ∈ (∂ f) x` is equivalent to `gradf = 0`.
/-- Proposition 17.4: if a convex `]-∞,+∞]`-valued function is Gâteaux differentiable at an
effective-domain point `x` with Gâteaux gradient `gradf`, then `x` is a global minimizer exactly
when the gradient vanishes. -/
theorem mem_argmin_iff_gateauxGradient_eq_zero
    (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hx : x ∈ effectiveDomain f) (gradf : H)
    (hgrad :
      HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDual ℝ H gradf) x) :
    x ∈ Argmin f ↔ gradf = 0 := by
  rw [argmin_eq_zeros_subdifferential, SetValuedOperator.mem_zeros_iff]
  constructor
  · intro hzero
    exact (gateauxGradient_eq_or_eq_zero_of_mem_subdifferential f hconv hx gradf hgrad hzero).elim
      id id
  · rintro rfl
    exact gateauxGradient_mem_subdifferential f hconv hx 0 hgrad

end DifferentiabilityOfConvexFunctions

end ERealFunction
