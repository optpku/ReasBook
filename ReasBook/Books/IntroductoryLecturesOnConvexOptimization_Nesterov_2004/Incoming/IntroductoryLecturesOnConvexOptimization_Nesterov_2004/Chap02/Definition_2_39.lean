/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_17
import ReasLib.Analysis.Convex.MaxAffineModel

open scoped Gradient
open InnerProductSpace

universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_39.lean
Definition 2.39 gives the affine approximation of a finite max-type objective on a real
Hilbert space. At a common base point `xBar`, take the first-order Taylor model
`firstOrderTaylorModelAt (fi i) xBar` of each component of the nonempty finite family and
combine the models pointwise with `maxTypeObjective`. The evaluation laws give the
finite maximum in terms of either the component models or their expanded gradient formula.
-/
#check (_root_.maxTypeAffineApproximation :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (ι → E → ℝ) → E → E → ℝ)

#check (_root_.maxTypeObjective :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι] {X : Type w},
    (ι → X → ℝ) → X → ℝ)

#check (_root_.maxTypeObjective_apply :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι] {X : Type w} (fi : ι → X → ℝ) (x : X),
    maxTypeObjective fi x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ fi i x))

#check (_root_.maxTypeObjective_le_iff :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι] {X : Type w} (fi : ι → X → ℝ) (x : X) (t : ℝ),
    maxTypeObjective fi x ≤ t ↔ ∀ i : ι, fi i x ≤ t)

#check (_root_.maxTypeObjective_convexOn :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι] {E : Type u} [AddCommMonoid E] [Module ℝ E]
    (s : Set E) (fi : ι → E → ℝ), (∀ i : ι, ConvexOn ℝ s (fi i)) →
    ConvexOn ℝ s (maxTypeObjective fi))

#check (_root_.maxTypeAffineApproximation_apply_firstOrderTaylorModelAt :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (fi : ι → E → ℝ) (xBar x : E),
    maxTypeAffineApproximation fi xBar x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ firstOrderTaylorModelAt (fi i) xBar x))

#check (_root_.maxTypeAffineApproximation_apply :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (fi : ι → E → ℝ) (xBar x : E),
    maxTypeAffineApproximation fi xBar x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ fi i xBar + inner ℝ (∇ (fi i) xBar) (x - xBar)))

#check (_root_.maxTypeAffineApproximation_convexOn :
  ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Set E), Convex ℝ s → ∀ (fi : ι → E → ℝ) (xBar : E),
    ConvexOn ℝ s (maxTypeAffineApproximation fi xBar))
