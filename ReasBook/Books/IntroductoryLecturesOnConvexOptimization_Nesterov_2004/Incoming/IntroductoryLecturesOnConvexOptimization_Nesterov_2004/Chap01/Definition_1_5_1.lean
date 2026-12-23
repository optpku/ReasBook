/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz

notation "𝒞^{" k "," p "}_{" L "}(" Q ")" => taylorCoeffLipschitzClass k p L Q

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_5_1.lean
Definition 1.5.1. The textbook class `C^{k,p}_L(Q)` consists of real-valued functions with
`p ≤ k` and a Taylor series through order `k` on `Q` whose `p`-th coefficient is
`L`-Lipschitz on `Q`.
-/
#check (_root_.taylorCoeffLipschitzClass : ℕ → ℕ → NNReal → Set E → Set (E → ℝ))

#check (_root_.mem_taylorCoeffLipschitzClass_iff :
  ∀ (k p : ℕ) (L : NNReal) (f : E → ℝ) (Q : Set E),
    f ∈ 𝒞^{k,p}_{L}(Q) ↔
      p ≤ k ∧ ∃ P : E → FormalMultilinearSeries ℝ E ℝ,
        HasFTaylorSeriesUpToOn k f P Q ∧ LipschitzOnWith L (fun x ↦ P x p) Q)

#check (@_root_.taylorCoeffLipschitzClass.order_le E _ _ :
  ∀ {k p : ℕ} {L : NNReal} {f : E → ℝ} {Q : Set E}, f ∈ 𝒞^{k,p}_{L}(Q) → p ≤ k)

#check (@_root_.taylorCoeffLipschitzClass.exists_taylorSeries E _ _ :
  ∀ {k p : ℕ} {L : NNReal} {f : E → ℝ} {Q : Set E}, f ∈ 𝒞^{k,p}_{L}(Q) →
    ∃ P : E → FormalMultilinearSeries ℝ E ℝ,
      HasFTaylorSeriesUpToOn k f P Q ∧ LipschitzOnWith L (fun x ↦ P x p) Q)

end

section

open scoped ContDiff

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

#check (@_root_.HasFTaylorSeriesUpToOn 𝕜 _ E _ _ F _ _ :
  ℕ∞ω → (E → F) → (E → FormalMultilinearSeries 𝕜 E F) → Set E → Prop)

/- On a uniquely differentiable set the witness coefficients through the prescribed order
agree with the iterated within derivatives. -/
#check (@_root_.HasFTaylorSeriesUpToOn.eq_iteratedFDerivWithin_of_uniqueDiffOn 𝕜 _ E _ _ F _ _ :
  ∀ {s : Set E} {f : E → F} {x : E} {n : ℕ∞ω} {P : E → FormalMultilinearSeries 𝕜 E F},
    HasFTaylorSeriesUpToOn n f P s → ∀ {m : ℕ}, m ≤ n → UniqueDiffOn 𝕜 s → x ∈ s →
      P x m = iteratedFDerivWithin 𝕜 m f s x)

/- Postcomposing a function with a continuous linear map postcomposes each Taylor coefficient. -/
#check (@_root_.HasFTaylorSeriesUpToOn.continuousLinearMap_comp 𝕜 E F G _ _ _ _ _ _ _ :
  ∀ {s : Set E} {f : E → F} {P : E → FormalMultilinearSeries 𝕜 E F} {n : ℕ∞ω}
    (g : F →L[𝕜] G), HasFTaylorSeriesUpToOn n f P s →
      HasFTaylorSeriesUpToOn n (g ∘ f) (fun x m ↦ g.compContinuousMultilinearMap (P x m)) s)

/- Adding functions with Taylor witnesses on the same set gives the sum of their witnesses. -/
#check (@_root_.HasFTaylorSeriesUpToOn.add 𝕜 _ E _ _ F _ _ :
  ∀ {s : Set E} {f : E → F} {P : E → FormalMultilinearSeries 𝕜 E F}
    {n : ℕ∞ω} {Q : E → FormalMultilinearSeries 𝕜 E F} {g : E → F},
      HasFTaylorSeriesUpToOn n f P s → HasFTaylorSeriesUpToOn n g Q s →
        HasFTaylorSeriesUpToOn n (f + g) (P + Q) s)

end
