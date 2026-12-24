/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Banach

open scoped InnerProduct InnerProductSpace

universe u v w

namespace ContinuousLinearMap

section Hilbert

variable {𝕜 : Type w} [RCLike 𝕜]
variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Helper for Example 21.3: the Gram term contributes the squared norm of `L x` to the real
inner product. -/
lemma adjointComp_reInner_eq_normSq (L : H →L[𝕜] K) (x : H) :
    RCLike.re ⟪(L† ∘L L) x, x⟫ = ‖L x‖ ^ 2 := by
  -- This is the standard Hilbert-space identity relating the adjoint Gram term to `‖L x‖²`.
  simpa using (L.apply_norm_sq_eq_inner_adjoint_left x).symm

/-- Helper for Example 21.3: the operator `Id + L† ∘L L` has the coercive lower bound needed for
the Hilbert-space invertibility criterion. -/
lemma oneAddAdjointComp_reInnerLowerBound (L : H →L[𝕜] K) (x : H) :
    ‖x‖ ^ 2 ≤ RCLike.re ⟪((1 + (L† ∘L L) : H →L[𝕜] H) x), x⟫ := by
  have hLx_nonneg : 0 ≤ ‖L x‖ ^ 2 := sq_nonneg ‖L x‖
  -- The identity part contributes `‖x‖²`, while the Gram term adds a nonnegative quantity.
  calc
    ‖x‖ ^ 2 = RCLike.re ⟪x, x⟫ := by
      exact (inner_self_eq_norm_sq x).symm
    _ ≤ RCLike.re ⟪x, x⟫ + ‖L x‖ ^ 2 := by
      linarith
    _ = RCLike.re ⟪x, x⟫ + RCLike.re ⟪(L† ∘L L) x, x⟫ := by
      rw [adjointComp_reInner_eq_normSq]
    _ = RCLike.re ⟪((1 + (L† ∘L L) : H →L[𝕜] H) x), x⟫ := by
      simp [inner_add_left]

/-- Example 21.3 (1): for a bounded linear map `L : H →L[𝕜] K` between Hilbert spaces, the
operator `Id + L† ∘L L` on `H` is bijective with continuous inverse, formalized as
`IsUnit (1 + L† ∘L L : H →L[𝕜] H)`. -/
theorem one_add_adjoint_comp_isUnit (L : H →L[𝕜] K) :
    IsUnit (1 + (L† ∘L L) : H →L[𝕜] H) := by
  let T : H →L[𝕜] H := 1 + (L† ∘L L)
  let c : NNReal := 1
  have hc : 0 < c := by
    simp [c]
  refine isUnit_of_forall_le_norm_inner_map T hc ?_
  intro x
  -- The helper lemma packages the coercive estimate needed by the bounded-operator criterion.
  calc
    ‖x‖ ^ 2 * c = ‖x‖ ^ 2 := by
      simp [c]
    _ ≤ RCLike.re ⟪T x, x⟫ := by
      simpa [T] using oneAddAdjointComp_reInnerLowerBound L x
    _ ≤ ‖⟪T x, x⟫‖ := by
      -- The scalar real part is bounded by the ambient norm of the inner product.
      exact RCLike.re_le_norm _

/-- Example 21.3 (2): for a bounded linear map `L : H →L[𝕜] K` between Hilbert spaces, the
operator `Id + L ∘L L†` on `K` is bijective with continuous inverse, formalized as
`IsUnit (1 + L ∘L L† : K →L[𝕜] K)`. -/
theorem one_add_comp_adjoint_isUnit (L : H →L[𝕜] K) :
    IsUnit (1 + (L ∘L L†) : K →L[𝕜] K) := by
  -- The companion operator is the previous theorem applied to the adjoint map `L†`.
  simpa using (one_add_adjoint_comp_isUnit (L†))

end Hilbert

end ContinuousLinearMap
