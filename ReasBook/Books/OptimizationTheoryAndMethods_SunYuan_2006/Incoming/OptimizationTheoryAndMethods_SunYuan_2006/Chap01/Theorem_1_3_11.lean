/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

-- Canonical convexity lemmas used for this item:
-- `ConvexOn.smul`, `ConvexOn.add`, `convexOn_const`.

section Theorem1311

/-
Chapter01 Theorem 1.3.11 (1) and (2): if `f` is convex on `S ⊆ ℝ^n` and `α ≥ 0`, then `α • f`
is convex on `S`; if `f` and `g` are convex on `S`, then `f + g` is convex on `S`.

These are the `EuclideanSpace ℝ (Fin n)` specializations of mathlib's
`ConvexOn.smul` and `ConvexOn.add`.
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

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_11.lean
Chapter01 Theorem 1.3.11 (3) states that a finite nonnegative linear combination of convex
functions is convex on a common convex set. The source statement on `S ⊆ ℝ^n` specializes
the generic result to `𝕜 = ℝ`, `E = EuclideanSpace ℝ (Fin n)`, and `β = ℝ`.
The source sum `∑ αᵢ fᵢ` is the `Finset`-indexed function sum `∑ i ∈ t, α i • f i`.
-/
#check (_root_.ConvexOn.finset_nonneg_weighted_sum :
  ∀ (t : Finset ι) (S : Set E) (f : ι → E → β) (α : ι → 𝕜),
    Convex 𝕜 S → (∀ i ∈ t, ConvexOn 𝕜 S (f i)) → (∀ i ∈ t, 0 ≤ α i) →
    ConvexOn 𝕜 S (∑ i ∈ t, α i • f i))

end Theorem1311
