/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.Affine

universe u v

variable {E : Type u} {E₁ : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_1_2.lean
Theorem 5.1.2. Continuous affine precomposition preserves self-concordance on the preimage
of the domain with the same constant. In finite dimension this includes the linear map plus
translation presentation `x ↦ A x + b`. -/
#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.comp_continuousAffineMap :
  ∀ {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf f → ∀ (g : E →ᴬ[ℝ] E₁),
      ConvexAnalysis.IsSelfConcordantOnWith (g ⁻¹' dom) Mf (f ∘ g))

#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.comp_affineMap :
  ∀ [FiniteDimensional ℝ E] {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf f → ∀ (g : E →ᵃ[ℝ] E₁),
      ConvexAnalysis.IsSelfConcordantOnWith (g ⁻¹' dom) Mf (f ∘ g))

namespace IsSelfConcordantOnWith

/-- In the line-derivative formulation, continuous affine precomposition preserves
self-concordance on the affine preimage with the same constant. -/
theorem comp_continuousAffineMap
    {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f) (g : E →ᴬ[ℝ] E₁) :
    IsSelfConcordantOnWith (g ⁻¹' dom) Mf (f ∘ g) :=
  iff_canonical.mpr ((iff_canonical.mp hf).comp_continuousAffineMap g)

/-- In the line-derivative formulation, precomposition with an affine map from a
finite-dimensional space preserves self-concordance on the affine preimage. -/
theorem comp_affineMap
    [FiniteDimensional ℝ E]
    {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f) (g : E →ᵃ[ℝ] E₁) :
    IsSelfConcordantOnWith (g ⁻¹' dom) Mf (f ∘ g) :=
  iff_canonical.mpr ((iff_canonical.mp hf).comp_affineMap g)

end IsSelfConcordantOnWith
