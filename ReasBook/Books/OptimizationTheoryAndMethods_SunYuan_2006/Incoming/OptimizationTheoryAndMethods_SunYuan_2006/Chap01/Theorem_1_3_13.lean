/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Convex.FirstOrder.Gradient
import ReasLib.Analysis.Convex.StrongConvex.FirstOrder
import ReasLib.Analysis.Convex.StrongConvexity.QuadraticShift

-- The textbook states these equivalences for nonempty open convex sets, but nonemptiness is
-- redundant for the Lean statements below.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_13.lean
Chapter01 Theorem 1.3.13 (1). The source states this on `ℝ^n`; the canonical Lean statement
uses an arbitrary real complete inner product space. If `S` is open and convex and
`f : E → ℝ` is differentiable on `S`, then `f` is convex on `S` if and only if
`f y ≥ f x + inner ℝ (gradient f x) (y - x)` for all `x, y ∈ S`. -/
#check (@_root_.convexOn_iff_gradient_support :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → Convex ℝ S → DifferentiableOn ℝ f S →
    (ConvexOn ℝ S f ↔
        ∀ x ∈ S, ∀ y ∈ S,
          f y ≥ f x + inner ℝ (gradient f x) (y - x)))

/- Chapter01 Theorem 1.3.13 (2). The source states this on `ℝ^n`; the canonical Lean statement
uses an arbitrary real complete inner product space. If `S` is open and convex and
`f : E → ℝ` is differentiable on `S`, then `f` is strictly convex on `S` if and only if
`f y > f x + inner ℝ (gradient f x) (y - x)` for all `x, y ∈ S` with `y ≠ x`. -/
#check (@_root_.strictConvexOn_iff_gradient_support :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → Convex ℝ S → DifferentiableOn ℝ f S →
    (StrictConvexOn ℝ S f ↔
        ∀ x ∈ S, ∀ y ∈ S, y ≠ x →
          f y > f x + inner ℝ (gradient f x) (y - x)))

/- Chapter01 Theorem 1.3.13 (3). The source states this on `ℝ^n`; the canonical Lean statement
uses an arbitrary real complete inner product space. If `S` is open and convex and
`f : E → ℝ` is differentiable on `S`, then `f` is uniformly, equivalently strongly, convex on
`S` if and only if there is a constant `c > 0` such that
`f y ≥ f x + inner ℝ (gradient f x) (y - x) + (c / 2) * ‖y - x‖ ^ 2`
for all `x, y ∈ S`, formalized as `∃ c > 0, StrongConvexOn S c f`. -/
#check (@_root_.exists_strongConvexOn_iff_ge_gradient_inner_sub_add_sq :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → Convex ℝ S → DifferentiableOn ℝ f S →
    ((∃ c > 0, StrongConvexOn S c f) ↔
        ∃ c > 0, ∀ x ∈ S, ∀ y ∈ S,
          f y ≥ f x + inner ℝ (gradient f x) (y - x) + (c / 2) * ‖y - x‖ ^ (2 : ℕ)))

#check (@_root_.ConvexOn.gradient_support_of_differentiableOn :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    IsOpen S → ConvexOn ℝ S f → DifferentiableOn ℝ f S →
    ∀ {x y : E}, x ∈ S → y ∈ S →
    f y ≥ f x + inner ℝ (gradient f x) (y - x))

#check (@_root_.convexOn_of_gradient_support :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ},
    Convex ℝ S →
    (∀ x ∈ S, ∀ y ∈ S, f y ≥ f x + inner ℝ (gradient f x) (y - x)) →
    ConvexOn ℝ S f)

#check (@_root_.hasGradientAt_sub_half_mul_norm_sq :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ}
    {c : ℝ} {x g : E}, HasGradientAt f g x →
    HasGradientAt (fun z ↦ f z - (c / 2) * ‖z‖ ^ (2 : ℕ)) (g - c • x) x)

#check (@_root_.sub_half_mul_norm_sq_supporting_iff :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c fx fy : ℝ} {x y g : E},
    fy - (c / 2) * ‖y‖ ^ (2 : ℕ) ≥
        fx - (c / 2) * ‖x‖ ^ (2 : ℕ) + inner ℝ (g - c • x) (y - x) ↔
      fy ≥ fx + inner ℝ g (y - x) + (c / 2) * ‖y - x‖ ^ (2 : ℕ))
