/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import ReasLib.Analysis.Calculus.LineMap
import ReasLib.Optimization.LineSearch.Taylor

open scoped Gradient

universe u

#check (_root_.AffineMap.hasDerivAt_add_smul :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    (x d : Point) (α t : ℝ),
    HasDerivAt (fun s : ℝ ↦ x + s • (α • d)) (α • d) t)

#check (_root_.AffineMap.contDiff_add_smul :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    (x d : Point) (α : ℝ),
    ContDiff ℝ 2 (fun t : ℝ ↦ x + t • (α • d)))

#check (_root_.AffineMap.mapsTo_unitInterval_add_smul :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    {D : Set Point} (x d : Point) (α : ℝ),
    segment ℝ x (x + α • d) ⊆ D →
    Set.MapsTo (fun t : ℝ ↦ x + t • (α • d)) (Set.uIcc (0 : ℝ) 1) D)

#check (_root_.LineSearch.contDiffOn_scaledProfile :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α : ℝ),
    segment ℝ x (x + α • d) ⊆ D →
    ContDiffOn ℝ 2 f D →
    ContDiffOn ℝ 2 (LineSearch.profile f x (α • d)) (Set.uIcc (0 : ℝ) 1))

#check (_root_.LineSearch.iteratedDerivWithin_one_scaledProfile_zero :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α : ℝ),
    IsOpen D →
    segment ℝ x (x + α • d) ⊆ D →
    ContDiffOn ℝ 2 f D →
    iteratedDerivWithin 1 (LineSearch.profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) 0 =
      α * inner ℝ (∇ f x) d)

#check (_root_.LineSearch.iteratedDerivWithin_two_scaledProfile :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α t : ℝ),
    IsOpen D →
    segment ℝ x (x + α • d) ⊆ D →
    ContDiffOn ℝ 2 f D →
    t ∈ Set.uIcc (0 : ℝ) 1 →
    iteratedDerivWithin 2 (LineSearch.profile f x (α • d)) (Set.uIcc (0 : ℝ) 1) t =
      α ^ (2 : ℕ) * inner ℝ d ((fderiv ℝ (∇ f) (x + t • (α • d))) d))

#check (_root_.LineSearch.profile_smul_direction_one :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    (f : Point → ℝ) (x d : Point) (α : ℝ),
    LineSearch.profile f x (α • d) 1 = LineSearch.profile f x d α)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Lemma_2_2_6.lean
Chapter02 Lemma 2.2.6. The line-search objective on a real Hilbert space has a second-order
integral expansion when the objective is C² on an open set containing the traced segment.
The one-variable Taylor integral remainder along the normalized line uses the Hessian operator
`fderiv ℝ (∇ f)`, with weight `1 - t` on the unit interval and a factor of `α²`. -/
#check (_root_.LineSearch.profile_eq_taylor_integral :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    {D : Set Point} (f : Point → ℝ) (x d : Point) (α : ℝ),
    IsOpen D →
    segment ℝ x (x + α • d) ⊆ D →
    ContDiffOn ℝ 2 f D →
    LineSearch.profile f x d α =
      f x + α * inner ℝ (∇ f x) d +
        α ^ (2 : ℕ) * ∫ t in 0..1,
          (1 - t) * inner ℝ d ((fderiv ℝ (∇ f) (x + (t * α) • d)) d))
