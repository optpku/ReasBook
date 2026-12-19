/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_1
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : ℕ) (f : E → ℝ) (s : Set E) (L : NNReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_10.lean
Definition 4.2.10. A nonnegative constant `L` is a Lipschitz constant for the `(p - 1)`-st
derivative of `f` on `s` when `f ∈ 𝒞^{p - 1,p - 1}_{L}(s)`. This means that `f` admits
a Taylor series through natural order `p - 1` on `s` whose coefficient at that order is
`L`-Lipschitz on `s`. It gives continuous differentiability through that order on `s`.
Under `UniqueDiffOn ℝ s`, the coefficient agrees on `s` with the iterated within derivative.
-/
#check (_root_.taylorCoeffLipschitzClass (p - 1) (p - 1) L s : Set (E → ℝ))

#check (_root_.mem_taylorCoeffLipschitzClass_iff (p - 1) (p - 1) L f s :
  f ∈ 𝒞^{p - 1,p - 1}_{L}(s) ↔
    p - 1 ≤ p - 1 ∧ ∃ P : E → FormalMultilinearSeries ℝ E ℝ,
      HasFTaylorSeriesUpToOn (p - 1 : ℕ) f P s ∧
        LipschitzOnWith L (fun x ↦ P x (p - 1)) s)

#check (@_root_.taylorCoeffLipschitzClass.contDiffOn E _ _ :
  ∀ {p : ℕ} {f : E → ℝ} {s : Set E} {L : NNReal},
    f ∈ 𝒞^{p - 1,p - 1}_{L}(s) → ContDiffOn ℝ (p - 1 : ℕ) f s)

#check (@_root_.taylorCoeffLipschitzClass.norm_sub_le_iteratedFDerivWithin E _ _ :
  ∀ {p : ℕ} {f : E → ℝ} {s : Set E} {L : NNReal},
    f ∈ 𝒞^{p - 1,p - 1}_{L}(s) → UniqueDiffOn ℝ s →
      ∀ {x y : E}, x ∈ s → y ∈ s →
        ‖iteratedFDerivWithin ℝ (p - 1) f s x - iteratedFDerivWithin ℝ (p - 1) f s y‖ ≤
          (L : ℝ) * ‖x - y‖)
