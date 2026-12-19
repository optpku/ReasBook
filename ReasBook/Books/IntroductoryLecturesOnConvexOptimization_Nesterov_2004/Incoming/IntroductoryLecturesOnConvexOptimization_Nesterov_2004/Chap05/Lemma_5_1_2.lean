/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.Loewner

open scoped Gradient
open scoped HessianLocalNorm

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_1_2.lean
Lemma 5.1.2: for a C³ function with positive-semidefinite Hessian on an open domain,
the diagonal cubic self-concordance bound is equivalent to the full trilinear estimate
with the same constant in the Hessian local norm. -/
#check (@_root_.ConvexAnalysis.diagonal_bound_iff_trilinear_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hdom_open : IsOpen dom)
    (hcont : ContDiffOn ℝ 3 f dom)
    (hH : ∀ {x : E} (hx : x ∈ dom), (hessian f x).IsPositive),
    (∀ {x : E} (hx : x ∈ dom) (u : E),
      |thirdDirectionalDerivative f x u| ≤
        2 * (Mf : ℝ) * ‖u‖[f; x] ^ (3 : ℕ)) ↔
      ∀ {x : E} (hx : x ∈ dom) (u₁ u₂ u₃ : E),
        |iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]| ≤
          2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖u₂‖[f; x] * ‖u₃‖[f; x])

namespace IsSelfConcordantOnWith

/-- A self-concordant function satisfies the full trilinear third-derivative estimate on its
domain. -/
theorem iteratedFDeriv_bound
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hself : IsSelfConcordantOnWith dom Mf f) {x : E} (hx : x ∈ dom) (u₁ u₂ u₃ : E) :
    |iteratedFDeriv ℝ 3 f x ![u₁, u₂, u₃]| ≤
      2 * (Mf : ℝ) * ‖u₁‖[f; x] * ‖u₂‖[f; x] * ‖u₃‖[f; x] := by
  exact (iff_canonical.mp hself).iteratedFDeriv_bound hx u₁ u₂ u₃

end IsSelfConcordantOnWith
