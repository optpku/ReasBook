/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open Filter
open scoped Topology

universe u v w z

namespace LinearMap

variable {A : Type z} [Preorder A]
variable {H : Type u} {G : Type v} {K : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Lemma 2.43: let `T` be a bilinear map between real Hilbert spaces that satisfies a global norm
bound. If the net `x_net` is bounded and converges weakly to `x`, and `u_net` converges strongly to
`u`, then `T (x_net a) (u_net a)` converges weakly to `T x u`. Weak convergence is convergence in
the canonical weak topology `WeakSpace ℝ _`. -/
-- Proof sketch: split `T (x_net a) (u_net a) = T (x_net a) (u_net a - u) + T (x_net a) u`. The
-- first term tends to `0` in norm by the norm bound and the boundedness of `x_net`. The second term
-- converges weakly to `T x u`, because the continuous linear map `T (·) u` is weakly continuous.
theorem tendsto_apply_bilinear_of_tendsto_of_bounded_range
    (T : H →ₗ[ℝ] G →ₗ[ℝ] K)
    (hT : ∃ beta : ℝ, 0 < beta ∧ ∀ x u, ‖T x u‖ ≤ beta * ‖x‖ * ‖u‖)
    {x_net : A → H} {u_net : A → G} {x : H} {u : G}
    (hx_bdd : Bornology.IsBounded (Set.range x_net))
    (hx : Tendsto (fun a ↦ toWeakSpace ℝ H (x_net a)) atTop (𝓝 (toWeakSpace ℝ H x)))
    (hu : Tendsto u_net atTop (𝓝 u)) :
    Tendsto (fun a ↦ toWeakSpace ℝ K (T (x_net a) (u_net a))) atTop
      (𝓝 (toWeakSpace ℝ K (T x u))) := by
  obtain ⟨beta, hbeta_pos, hbeta⟩ := hT
  obtain ⟨R, hR⟩ := hx_bdd.exists_norm_le
  -- The part in which `u_net a - u` occurs tends to `0` in norm.
  have hu_sub : Tendsto (fun a ↦ ‖u_net a - u‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hu
  have hsmall : Tendsto (fun a ↦ T (x_net a) (u_net a - u)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun a ↦ beta * R * ‖u_net a - u‖) (fun a ↦ ?_) ?_
    · have hxa : ‖x_net a‖ ≤ R := hR _ (Set.mem_range_self a)
      exact (hbeta _ _).trans (by gcongr)
    · simpa using hu_sub.const_mul (beta * R)
  have hsmall_weak :
      Tendsto (fun a ↦ toWeakSpace ℝ K (T (x_net a) (u_net a - u))) atTop
        (𝓝 (toWeakSpace ℝ K 0)) :=
    ((toWeakSpaceCLM ℝ K).continuous.tendsto 0).comp hsmall
  -- The part with the fixed vector `u` is the image of `x_net` under a continuous linear map.
  have hfixed :
      Tendsto (fun a ↦ toWeakSpace ℝ K (T (x_net a) u)) atTop (𝓝 (toWeakSpace ℝ K (T x u))) :=
    ((WeakSpace.map ((T.mkContinuous₂ beta hbeta).flip u)).continuous.tendsto
      (toWeakSpace ℝ H x)).comp hx
  have hsum := hsmall_weak.add hfixed
  simpa only [← map_add, sub_add_cancel, zero_add] using hsum

end LinearMap
