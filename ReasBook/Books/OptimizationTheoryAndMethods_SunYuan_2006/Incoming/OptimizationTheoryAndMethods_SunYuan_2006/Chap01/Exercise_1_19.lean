/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

-- Semantic recall hits verified for this item: `ConvexOn.smul`, `ConvexOn.add`, and the
-- weighted-sum theorem `ConvexOn.finset_nonneg_weighted_sum`.

/-
Chapter01 Exercise 1.19

This exercise is already recorded upstream in `Theorem_1_3_11.lean`. Parts (1) and (2) are
direct recalls of mathlib's owner theorems `ConvexOn.smul` and `ConvexOn.add`, while part (3)
uses `ConvexOn.finset_nonneg_weighted_sum`.
-/
#check (_root_.ConvexOn.smul :
  ∀ {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ},
    0 ≤ α → ConvexOn ℝ S f → ConvexOn ℝ S (α • f))
#check (_root_.ConvexOn.add :
  ∀ {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ},
    ConvexOn ℝ S f → ConvexOn ℝ S g → ConvexOn ℝ S (f + g))

variable {𝕜 E β ι : Type*} [CommSemiring 𝕜] [PartialOrder 𝕜]
variable [AddCommMonoid E] [SMul 𝕜 E]
variable [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
variable [Module 𝕜 β] [PosSMulMono 𝕜 β]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_19.lean
Part (3) checks convexity of a finite nonnegative weighted sum of functions
that are convex on a common convex set.
-/
#check (_root_.ConvexOn.finset_nonneg_weighted_sum :
  ∀ (t : Finset ι) (S : Set E) (f : ι → E → β) (α : ι → 𝕜),
    Convex 𝕜 S → (∀ i ∈ t, ConvexOn 𝕜 S (f i)) → (∀ i ∈ t, 0 ≤ α i) →
    ConvexOn 𝕜 S (∑ i ∈ t, α i • f i))
