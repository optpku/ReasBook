/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.Optimization.LineSearch.DescentDirection
import ReasLib.Analysis.Calculus.DerivativeSign

open Filter
open SignType
open scoped Topology

section Chapter01Definition143

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- The source-facing predicate for Chapter01 Definition 1.4.3 names descent directions.
The core/canonical owner underneath is mathlib's gradient API on real complete inner-product
spaces. Since `gradient f x = 0` when `f` is not differentiable at `x`, the negativity of
`inner ℝ (gradient f x) d` already forces differentiability, so that theorem belongs in the
derived API rather than as primitive data of the definition. -/

#check @_root_.IsDescentDirectionAt

/-- The predicate `IsDescentDirectionAt` is proof-irrelevant. -/
instance isDescentDirectionAt_subsingleton (f : E → ℝ) (x d : E) :
    Subsingleton (IsDescentDirectionAt f x d) := inferInstance

#check @_root_.IsDescentDirectionAt.inner_gradient_neg

#check @_root_.IsDescentDirectionAt.direction_ne

#check @_root_.IsDescentDirectionAt.gradient_ne

#check @_root_.IsDescentDirectionAt.differentiableAt

#check @_root_.isDescentDirectionAt_iff

#check @_root_.inner_gradient_nonpos_or_neg_nonpos

#check @_root_.isDescentDirectionAt_or_neg

#check @_root_.exists_posInterval_lt_zero_of_hasDerivAt_neg_zero

/-- Helper for Chapter01 Definition 1.4.3: the slice `α ↦ f (x + α • d) - f x` has derivative
`inner ℝ (gradient f x) d` at `0`. -/
lemma descentSlice_hasDerivAt {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    HasDerivAt (fun α : ℝ => f (x + α • d) - f x) (inner ℝ (gradient f x) d) 0 := by
  -- Differentiate the affine ray `α ↦ x + α • d`.
  have hray : HasDerivAt (fun α : ℝ => x + α • d) d 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const d).const_add x
  -- Compose the Fréchet derivative of `f` at `x` with that ray.
  have hfd :
      HasFDerivAt f (fderiv ℝ f x) ((fun α : ℝ => x + α • d) 0) := by
    simpa using h.differentiableAt.hasFDerivAt
  have hsliceComp :
      HasDerivAt (f ∘ fun α : ℝ => x + α • d) (fderiv ℝ f x d) 0 := by
    exact hfd.comp_hasDerivAt (x := (0 : ℝ)) hray
  have hslice :
      HasDerivAt (fun α : ℝ => f (x + α • d)) (fderiv ℝ f x d) 0 := by
    change HasDerivAt (f ∘ fun α : ℝ => x + α • d) (fderiv ℝ f x d) 0
    exact hsliceComp
  -- Subtracting the constant value `f x` keeps the same derivative.
  simpa using hslice.sub_const (f x)

#check @_root_.IsDescentDirectionAt.exists_localDecrease

#check @_root_.isDescentDirectionAt_iff_differentiableAt_and_inner_gradient_neg

end Chapter01Definition143
