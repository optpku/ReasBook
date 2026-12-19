/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_56
import ReasLib.Analysis.Convex.Conjugate.RestrictedDual

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_16.lean
For a real-valued function `F` concave on the feasible set `Q`, the scaled restricted dual
function of its canonical `WithTop` lift at a feasible base point `xBar` and scale `τ ∈ [0, 1]`
lies between zero and `τ` times the unscaled value at the same continuous dual functional `s`.

The lower bound comes from the feasible choice `x = xBar`, where the affine gap is zero.
For the upper bound, write `y = (1 - τ) • xBar + τ • x`. Concavity keeps `y` in `Q` and gives
`F y ≥ (1 - τ) * F xBar + τ * F x`, hence
`s (xBar - y) + F xBar - F y ≤ τ * (s (xBar - x) + F xBar - F x)`.
Taking suprema yields the factor-`τ` estimate.
-/
#check (_root_.scaledRestrictedDualFunction_mem_Icc_of_concaveOn :
  ∀ {Q : Set E} {F : E → ℝ} (hF : ConcaveOn ℝ Q F)
    {xBar : E} (hxBar : xBar ∈ Q) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (s : StrongDual ℝ E),
    scaledRestrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ))
        ⟨xBar, by simp [hxBar, withTopEffectiveDomain]⟩ τ s ∈
      Set.Icc (0 : WithTop ℝ)
        ((τ : WithTop ℝ) * restrictedDualFunction Q (fun x ↦ (F x : WithTop ℝ))
          ⟨xBar, by simp [hxBar, withTopEffectiveDomain]⟩ s))
