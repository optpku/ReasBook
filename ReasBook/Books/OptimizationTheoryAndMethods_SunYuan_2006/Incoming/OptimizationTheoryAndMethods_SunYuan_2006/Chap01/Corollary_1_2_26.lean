/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.FDeriv.Estimates

open Filter

universe u w

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Corollary_1_2_26.lean
Chapter01 Corollary 1.2.26: under the hypotheses of Theorem 1.2.25, if
`A : E ≃L[ℝ] E` identifies the derivative `fderiv ℝ F x` at `x` and
`ω t = max ‖u t - x‖ ‖v t - x‖` tends to `0` along `l`, then the limsup of the
error ratio, viewed in `ENNReal` via `ENNReal.ofReal`, is bounded by the condition
number `‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖` times the limsup of the
corresponding image ratio in the same canonical codomain.
-/
#check (_root_.limsup_norm_div_norm_le_of_fderiv_equiv :
    ∀ {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type u}
    (D : Set E)
    (F : E → E)
    (x : E)
    (γ : NNReal)
    (A : E ≃L[ℝ] E)
    (u v : α → E)
    (l : Filter α)
    (hD_open : IsOpen D)
    (hD_convex : Convex ℝ D)
    (hx : x ∈ D)
    (hcont : ContDiffOn ℝ 1 F D)
    (hLip : LipschitzOnWith γ (fderiv ℝ F) D)
    (hA : fderiv ℝ F x = (A : E →L[ℝ] E))
    (hω : Tendsto (fun t ↦ max ‖u t - x‖ ‖v t - x‖) l (nhds 0))
    (hv_ne : ∀ᶠ t in l, v t ≠ x)
    (hFv_ne : ∀ᶠ t in l, F (v t) ≠ F x),
    l.limsup (fun t ↦ ENNReal.ofReal (‖u t - x‖ / ‖v t - x‖)) ≤
      ENNReal.ofReal (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        l.limsup (fun t ↦ ENNReal.ofReal (‖F (u t) - F x‖ / ‖F (v t) - F x‖)))
