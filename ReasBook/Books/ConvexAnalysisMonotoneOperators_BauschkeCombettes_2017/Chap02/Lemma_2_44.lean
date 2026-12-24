/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_43

universe u v

open Filter
open scoped Topology

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : Type v} [Preorder A]

/-- Lemma 2.44: in a real Hilbert space, if the net `xₐ` is bounded and converges weakly to `x`, and
`uₐ` converges strongly to `u`, then `inner ℝ (xₐ a) (uₐ a)` converges to `inner ℝ x u`. Weak
convergence is convergence in the canonical weak topology `WeakSpace ℝ H`. -/
-- Proof sketch: apply Lemma 2.43 to the inner product, viewed as a bilinear map into `ℝ`. This
-- gives weak convergence in `ℝ`; testing it against the identity functional gives convergence.
theorem tendsto_inner_of_bounded_left
    {xₐ uₐ : A → H} {x u : H}
    (hxₐ_bdd : Bornology.IsBounded (Set.range xₐ))
    (hxₐ : Tendsto (fun a ↦ toWeakSpace ℝ H (xₐ a)) atTop (𝓝 (toWeakSpace ℝ H x)))
    (huₐ : Tendsto uₐ atTop (𝓝 u)) :
    Tendsto (fun a ↦ inner ℝ (xₐ a) (uₐ a)) atTop (𝓝 (inner ℝ x u)) := by
  have hbound : ∃ beta : ℝ, 0 < beta ∧ ∀ y v : H, ‖innerₗ H y v‖ ≤ beta * ‖y‖ * ‖v‖ :=
    ⟨1, one_pos, fun y v ↦ by simpa using norm_inner_le_norm (𝕜 := ℝ) y v⟩
  have hweak :=
    LinearMap.tendsto_apply_bilinear_of_tendsto_of_bounded_range (innerₗ H) hbound hxₐ_bdd hxₐ huₐ
  exact ((WeakBilin.eval_continuous ((topDualPairing ℝ ℝ).flip)
    (ContinuousLinearMap.id ℝ ℝ)).tendsto (toWeakSpace ℝ ℝ (innerₗ H x u))).comp hweak
