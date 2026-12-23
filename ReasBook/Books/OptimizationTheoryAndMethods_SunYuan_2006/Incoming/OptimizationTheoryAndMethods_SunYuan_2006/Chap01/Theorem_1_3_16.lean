/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.GradientMonotonicity
import ReasLib.Analysis.Convex.StrongConvex.FirstOrder

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_16.lean
Theorem 1.3.16 (1). Let `S` be a convex subset of an open set `D` on which `f`
is differentiable. Then `f` is convex on `S` exactly when the ambient gradient
restricted to `S` is monotone. The textbook states all three parts for Euclidean
space; the statements below hold in complete real inner product spaces. -/
#check (@_root_.convexOn_iff_innerMonotoneOn_gradient :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D S : Set E} {f : E → ℝ},
    IsOpen D → S ⊆ D → Convex ℝ S → DifferentiableOn ℝ f D →
      (ConvexOn ℝ S f ↔ InnerMonotoneOn (fun x : S ↦ gradient f x) Set.univ))

/- Theorem 1.3.16 (2). Under the same hypotheses, strict convexity is equivalent
to strict monotonicity of the ambient gradient on distinct feasible points. -/
#check (@_root_.strictConvexOn_iff_innerStrictMonotoneOn_gradient :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D S : Set E} {f : E → ℝ},
    IsOpen D → S ⊆ D → Convex ℝ S → DifferentiableOn ℝ f D →
      (StrictConvexOn ℝ S f ↔ InnerStrictMonotoneOn (fun x : S ↦ gradient f x) Set.univ))

/- Theorem 1.3.16 (3). Under the same hypotheses, strong (uniform) convexity with
some positive modulus is equivalent to strong monotonicity of the ambient gradient on
the feasible subtype, with one positive modulus for all pairs of feasible points. -/
#check (@_root_.exists_strongConvexOn_iff_innerStrongMonotoneOn_gradient :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D S : Set E} {f : E → ℝ},
    IsOpen D → S ⊆ D → Convex ℝ S → DifferentiableOn ℝ f D →
      ((∃ c > 0, StrongConvexOn S c f) ↔
        InnerStrongMonotoneOn (fun x : S ↦ gradient f x) Set.univ))
