/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open Filter
open scoped InnerProductSpace Topology

universe u v

variable {A : Type v} [Preorder A] [IsDirectedOrder A]
variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

-- Proof sketch: test the weak convergence against `x` itself. By Cauchy--Schwarz,
-- `⟪x, ξ a⟫ ≤ ‖x‖ * ‖ξ a‖`, and the left-hand side tends to `‖x‖ ^ 2`, so `‖ξ a‖` eventually
-- exceeds every number below `‖x‖`.
/-- Lemma 2.42: the norm on a Hilbert space is lower semicontinuous with respect to weak
convergence of nonempty directed nets whose norms are bounded along the net. Boundedness is needed
because the `liminf` is taken in `ℝ`, where it equals `0` along a net whose norms tend to infinity;
weakly convergent sequences satisfy it automatically. -/
theorem norm_le_liminf_of_tendsto_weakly (ξ : A → 𝓗) (x : 𝓗)
    [Nonempty A]
    (hξ : Tendsto (fun a ↦ toWeakSpace ℝ 𝓗 (ξ a)) atTop (𝓝 (toWeakSpace ℝ 𝓗 x)))
    (hbdd : atTop.IsBoundedUnder (· ≤ ·) fun a ↦ ‖ξ a‖) :
    ‖x‖ ≤ Filter.liminf (fun a ↦ ‖ξ a‖) atTop := by
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) fun a ↦ ‖ξ a‖ := hbdd.isCoboundedUnder_ge
  rcases (norm_nonneg x).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact le_liminf_of_le hcobdd (Eventually.of_forall fun a ↦ norm_nonneg _)
  have hinner : Tendsto (fun a ↦ ⟪x, ξ a⟫_ℝ) atTop (𝓝 ⟪x, x⟫_ℝ) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ 𝓗).flip (innerSL ℝ x)).tendsto _).comp hξ
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le hcobdd ?_
  have hlt : c * ‖x‖ < ⟪x, x⟫_ℝ := by
    rw [real_inner_self_eq_norm_mul_norm]
    exact mul_lt_mul_of_pos_right hc hpos
  filter_upwards [hinner.eventually_const_lt hlt] with a ha
  refine le_of_mul_le_mul_right ?_ hpos
  linarith [real_inner_le_norm x (ξ a), mul_comm ‖x‖ ‖ξ a‖]
