/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_47
import Mathlib.Analysis.Convex.Intrinsic
import ReasLib.Analysis.Convex.StrongConvex.Minimizer

open scoped StrongConvex WithTopConvexAnalysis

namespace StrongConvexOn

variable {n : ℕ}

/-- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_45.lean
Theorem 3.45. If `Q ⊂ ℝ^n` is nonempty and `f ∈ 𝒮^0_μ(Q)`, then every nonempty constrained
level set `L_α = {x ∈ Q : f x ≤ α}` is bounded. The lift of `f` to `WithTop ℝ` presents the
same set through `constrainedSublevelSet`. -/
theorem boundedSublevels_of_mem_S0On
    {Q : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : f ∈ 𝒮^0_μ(Q)) (hQ_nonempty : Q.Nonempty) :
    ∀ α : ℝ,
      (constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α).Nonempty →
        Bornology.IsBounded
          (constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α) := by
  intro α _
  obtain ⟨hμ, hstrong⟩ := mem_S0On_iff.mp hf
  exact hstrong.isBounded_constrainedSublevelSet hμ

end StrongConvexOn
