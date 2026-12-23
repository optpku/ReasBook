/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Function
import ReasLib.Order.Epigraph

-- Domain-style sampling for this item:
-- `ReasLib.Order.Epigraph` defines `Function.epigraphOn`.
-- `ConvexOn.convex_epigraph`, `convexOn_iff_convex_epigraph`, and
-- `convexOn_of_convex_epigraph` in mathlib are the core/canonical API.

section Theorem138

variable {𝕜 E β : Type*}
variable [Semiring 𝕜] [PartialOrder 𝕜]
variable [AddCommMonoid E] [SMul 𝕜 E]
variable [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
variable [Module 𝕜 β] [PosSMulMono 𝕜 β]
variable (s : Set E) (f : E → β)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_8.lean
Chapter01 Theorem 1.3.8. A function is convex on `s` if and only if its
epigraph `Function.epigraphOn s f` is convex. This is mathlib's
`convexOn_iff_convex_epigraph` stated using the epigraph from `ReasLib.Order.Epigraph`.
The equivalence applies in particular to the book's setting `S ⊆ ℝ^n` and `f : S → ℝ`,
and it also holds for an empty base set. -/
#check (_root_.convexOn_iff_convex_epigraph : ConvexOn 𝕜 s f ↔ Convex 𝕜 (Function.epigraphOn s f))

end Theorem138
