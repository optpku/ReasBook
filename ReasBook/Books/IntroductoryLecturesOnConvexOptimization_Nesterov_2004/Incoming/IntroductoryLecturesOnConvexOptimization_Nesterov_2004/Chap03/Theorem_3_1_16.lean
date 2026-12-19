/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_5_2

noncomputable section

open scoped ConvexAnalysis WithTopConvexAnalysis

/- Theorem 3.1.16 specializes the Fenchel dual, bidual, and subdifferential results
to `ℝ ∪ {+∞}`-valued functions on `ℝⁿ`. The domain of the `EReal`-valued Fenchel
dual consists of points where its value is finite, excluding both infinities. -/

section

variable {n : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ}
variable {x : EuclideanSpace ℝ (Fin n)}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_16.lean
Theorem 3.1.16 (1): in the Euclidean specialization `E = EuclideanSpace ℝ (Fin n)`, the
Fenchel bidual is bounded above by the original value at every point of the effective
domain of `f`. -/
#check
  (_root_.fenchelBidual_le_of_mem_dom :
    x ∈ withTopEffectiveDomain f → (f⋆⋆) x ≤ withTopToEReal (f x))

/- Theorem 3.1.16 (2): in the Euclidean specialization `E = EuclideanSpace ℝ (Fin n)`, every
subgradient belongs to the effective domain of the Fenchel dual. -/
#check
  (_root_.subdifferential_subset_finite_domain_fenchelDual :
    ∂ f(x) ⊆ finite_domain (f⋆))

/- Theorem 3.1.16 (3): in the Euclidean specialization `E = EuclideanSpace ℝ (Fin n)`, nonempty
subdifferential implies Fenchel-bidual equality at `x`. -/
#check
  (_root_.fenchelBidual_eq_of_subdifferential_nonempty :
    (∂ f(x)).Nonempty → (f⋆⋆) x = withTopToEReal (f x))

end

end
