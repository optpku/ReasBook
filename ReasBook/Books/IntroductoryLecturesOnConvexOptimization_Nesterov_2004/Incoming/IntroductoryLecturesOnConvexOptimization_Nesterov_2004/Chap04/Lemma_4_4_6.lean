/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_4_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_1
import ReasLib.Analysis.InnerProductSpace.SingularValues

open scoped InnerProduct MinimalSingularValue

universe u v w

/-
 Lemma 4.4.6 lies in the Hilbert-space adjoint / singular-value domain.

Sampled owner-style declarations:
- `minimalSingularValue` with notation `σ_min(A)` in `Definition_4_4_5`, the chapter owner for the
  textbook least singular value;
- the recall-only owner `#check (0 < σ_min(A†))` in `Definition_4_4_6`, which already expresses
  dual nondegeneracy canonically;
- `ContinuousLinearMap.minimalSingularValue_mul_norm_le` in `Proposition_4_4_1`, the owner-derived
  lower bound attached to `σ_min`;
- `LinearMap.orthogonal_ker` and `LinearMap.finrank_range_adjoint` in mathlib, the finite-
  dimensional adjoint owners relating `ker(A)ᗮ`, `range(A†)`, and the shared rank of `A` and
  `A†`.

Source/core/bridge triage:
- source-facing: the textbook pointwise conclusion that each right-hand side `b` has a controlled
  preimage;
- core/canonical: the dual nondegeneracy proposition `0 < σ_min(A†)`;
- bridge/view: the canonical decomposition of a preimage into its `ker(A)` and `ker(A)ᗮ`
  components, with the latter identified with `range(A†)`.
-/

-- Proof sketch: Proposition 4.4.1 applied to `A†` makes `A†` injective, hence
-- `finrank range(A†) = finrank E₂`. By `LinearMap.finrank_range_adjoint`, the same holds for
-- `A`, so `A` is surjective. Decompose any preimage `x₀` of `b` as `y + z` with
-- `y ∈ ker(A)` and `z ∈ ker(A)ᗮ = range(A†)`. Writing `z = A† w`, the adjoint identity gives
-- `‖z‖² ≤ ‖A z‖ ‖w‖`, while Proposition 4.4.1 on `A†` bounds
-- `‖w‖ ≤ ‖z‖ / σ_min(A†)`. Cancelling one factor of `‖z‖` yields
-- `σ_min(A†) * ‖z‖ ≤ ‖A z‖ = ‖b‖`.

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Lemma_4_4_6.lean -/
#check (_root_.ContinuousLinearMap.exists_preimage_norm_le_of_adjoint_minimalSingularValue_pos :
  ∀ {𝕜 : Type w} {E₁ : Type u} {E₂ : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁] [FiniteDimensional 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] [FiniteDimensional 𝕜 E₂]
    (A : E₁ →L[𝕜] E₂) (_ : 0 < σ_min(A†)) (b : E₂),
    ∃ x : E₁, A x = b ∧ ‖x‖ ≤ ‖b‖ / σ_min(A†))
