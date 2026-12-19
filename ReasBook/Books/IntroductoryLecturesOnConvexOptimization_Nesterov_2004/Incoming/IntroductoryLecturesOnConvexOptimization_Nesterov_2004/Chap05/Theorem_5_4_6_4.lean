/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_6
import ReasLib.Analysis.Calculus.Gradient.ProdL2
import ReasLib.Analysis.Convex.CompositionPotential

open scoped Gradient

universe u v w

-- Proof sketch: differentiate the map `(x, z) ↦ (ξ x, z)` at `(x, z)`, obtaining the lifted
-- direction `(Dξ(x)[h], v)`, and then apply the chain rule together with the gradient pairing
-- formula for the directional derivative of `Φ` at `(ξ x, z)`.
/- Theorem 5.4.6.4: under the auxiliary data from Definition 5.4.6.6, if `ξ` is
differentiable at `x` and `Φ` is differentiable at `(ξ x, z)`, then the first directional
derivative of `ψ(x, z) = Φ (ξ x, z)` in direction `(h, v)` splits into the `y`-gradient term
paired with `Dξ(x)[h]` and the `z`-gradient term paired with `v`. -/
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_4.lean -/
#check (_root_.compositionPotential_lineDeriv_eq_sum_partialGradient_pairings :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃],
  ∀ {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {x h : E₁} {z v : E₃},
    DifferentiableAt ℝ ξ x → DifferentiableAt ℝ Φ (ξ x, z) →
      lineDeriv ℝ (compositionPotential Φ ξ) (x, z) (h, v) =
        inner ℝ (∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x)) (fderiv ℝ ξ x h) +
          inner ℝ (∇ (fun z' : E₃ ↦ Φ (ξ x, z')) z) v)

-- Proof sketch: identify the gradient of the ambient bridge
-- `w ↦ Φ w.ofLp` on the canonical `L²` product owner `Z = WithLp 2 (E₂ × E₃)` with the pair of
-- partial gradients, then expand the `L²` inner product against
-- `WithLp.toLp 2 (Dξ(x)[h], v)`.
/- With the canonical `L²` product inner-product structure on `Z = WithLp 2 (E₂ × E₃)`, the
sum of the partial-gradient pairings is the ambient gradient pairing of `w ↦ Φ w.ofLp` against
the lifted direction `WithLp.toLp 2 (u, v)`. -/
#check (_root_.sum_partialGradient_pairings_eq_inner_gradient_pair :
  ∀ {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃],
  ∀ {Φ : E₂ × E₃ → ℝ} {y u : E₂} {z v : E₃},
    DifferentiableAt ℝ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z)) →
      inner ℝ (∇ (fun y' : E₂ ↦ Φ (y', z)) y) u +
        inner ℝ (∇ (fun z' : E₃ ↦ Φ (y, z')) z) v =
      inner ℝ (∇ (fun w : WithLp 2 (E₂ × E₃) ↦ Φ w.ofLp) (WithLp.toLp 2 (y, z)))
        (WithLp.toLp 2 (u, v)))
