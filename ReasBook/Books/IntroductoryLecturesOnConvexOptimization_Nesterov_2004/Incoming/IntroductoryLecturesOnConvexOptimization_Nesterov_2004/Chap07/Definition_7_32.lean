/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_27
import ReasLib.Analysis.Convex.Ellipsoid.Rounding

open scoped EllipsoidNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_32.lean
Definition 7.32 describes a `γ n`-rounding of a convex set `C ⊆ ℝⁿ` with nonempty interior.
It consists of a center `v` and a positive-definite matrix `G` such that `γ > 1`, the
unit ellipsoid `W[1](v, G)` is contained in `C`, and `C` is contained in the outer
ellipsoid `W[(γ * (n : ℝ))](v, G)`. The two inclusions come from the underlying
`β`-rounding with `β = γ * (n : ℝ)`. The center lies in the interior of the inner
positive-definite ellipsoid, so it lies in the interior of `C`.
-/
#check (@_root_.IsGammaNRounding :
  ∀ {n : ℕ}, Set (EuclideanSpace ℝ (Fin n)) → ℝ → Matrix (Fin n) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin n) → Prop)

#check (@_root_.IsGammaNRounding.center_mem_interior :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}, IsGammaNRounding C γ G v → v ∈ interior C)

#check (@_root_.IsGammaNRounding.interior_nonempty :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}, IsGammaNRounding C γ G v → (interior C).Nonempty)

#check (@_root_.IsGammaNRounding.unit_matrixEllipsoid_subset :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}, IsGammaNRounding C γ G v → W[1](v, G) ⊆ C)

#check (@_root_.IsGammaNRounding.subset_outer_ellipsoid :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}, IsGammaNRounding C γ G v → C ⊆ W[(γ * (n : ℝ))](v, G))

#check (@_root_.IsGammaNRounding.toBetaRoundingFact :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)}, IsGammaNRounding C γ G v →
      Fact (IsBetaRounding C (γ * (n : ℝ)) G v))
