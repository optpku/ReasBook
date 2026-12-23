/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_3_7
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_6

noncomputable section

open scoped Matrix

section

variable {n : ℕ}

namespace SpaceDilationMethod

variable (method : _root_.SpaceDilationMethod n)

/-- `method.HasSourceEllipsoidBoundAt xStar k` records the theorem-side ellipsoid bound at stage
`k` for a fixed optimal witness `xStar`. -/
def HasSourceEllipsoidBoundAt (xStar : Chapter14.Point n) (k : ℕ) : Prop :=
  (method.dilation k).PosDef ∧
    dotProduct (method.iterate k - xStar)
      (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) ≤
        method.initialScale ^ (2 : ℕ)

/-- Unfolding `method.HasSourceEllipsoidBoundAt xStar k` gives the source ellipsoid bound at
stage `k`. -/
theorem hasSourceEllipsoidBoundAt_iff (xStar : Chapter14.Point n) (k : ℕ) :
    method.HasSourceEllipsoidBoundAt xStar k ↔
      (method.dilation k).PosDef ∧
        dotProduct (method.iterate k - xStar)
          (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) ≤
            method.initialScale ^ (2 : ℕ) :=
  Iff.rfl

/-- `method.HasSourceEllipsoidInvariant` records the theorem-side admissibility invariant used in
the textbook proof of Chapter14 Theorem 14.3.8: some optimal point `xStar ∈ S⋆[method.objective]`
stays in every dilation ellipsoid centered at `x_k`, so the inverse quadratic form of
`x_k - xStar` with respect to `H_k` is bounded by `α^2`, where `α = method.initialScale`. -/
def HasSourceEllipsoidInvariant : Prop :=
  ∃ xStar ∈ S⋆[method.objective],
    ∀ k : ℕ, 1 ≤ k → method.HasSourceEllipsoidBoundAt xStar k

/-- Unfolding `method.HasSourceEllipsoidInvariant` gives the source ellipsoid-invariance
condition used in the proof of Chapter14 Theorem 14.3.8. -/
theorem hasSourceEllipsoidInvariant_iff :
    method.HasSourceEllipsoidInvariant ↔
      ∃ xStar ∈ S⋆[method.objective],
        ∀ k : ℕ, 1 ≤ k →
          (method.dilation k).PosDef ∧
            dotProduct (method.iterate k - xStar)
              (Matrix.toEuclideanLin ((method.dilation k)⁻¹) (method.iterate k - xStar)) ≤
                method.initialScale ^ (2 : ℕ) := by
  constructor
  · rintro ⟨xStar, hxStar, hbound⟩
    refine ⟨xStar, hxStar, fun k hk ↦ ?_⟩
    exact (method.hasSourceEllipsoidBoundAt_iff xStar k).1 (hbound k hk)
  · rintro ⟨xStar, hxStar, hbound⟩
    refine ⟨xStar, hxStar, fun k hk ↦ ?_⟩
    exact (method.hasSourceEllipsoidBoundAt_iff xStar k).2 (hbound k hk)

/-- Source-faithful run owner for Chapter14 Theorem 14.3.8: the base
`_root_.SpaceDilationMethod n` already records the visible Step-2/Step-3 recursion from
Algorithm 14.3.7 with the fixed constants from `(14.3.40)`, while this theorem-local owner adds
only the sequence-side ellipsoid data used by the textbook proof, namely that one optimal witness
`xStar ∈ S⋆[method.objective]` stays inside every recorded dilation ellipsoid. This keeps the
public theorem on a run object rather than on a separate proof-style transition hypothesis over
all candidate points. -/
structure Theorem1438Run (n : ℕ) extends _root_.SpaceDilationMethod n where
  sourceEllipsoidInvariant : toSpaceDilationMethod.HasSourceEllipsoidInvariant

/-- Smart constructor for the source-faithful Algorithm 14.3.7 run used by
Chapter14 Theorem 14.3.8. -/
def toTheorem1438Run
    (method : _root_.SpaceDilationMethod n)
    (hSourceEllipsoidInvariant : method.HasSourceEllipsoidInvariant) :
    Theorem1438Run n where
  toSpaceDilationMethod := method
  sourceEllipsoidInvariant := hSourceEllipsoidInvariant

end SpaceDilationMethod

end
