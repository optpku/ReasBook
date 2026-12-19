/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Geometry.Convex.Ray

universe u v

#check (_root_.Set.affineRay :
  ∀ (𝕜 : Type u) [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    {V : Type v} [AddCommGroup V] [Module 𝕜 V], V → V → Set V)

#check (_root_.Set.mem_affineRay_iff :
  ∀ {𝕜 : Type u} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    {V : Type v} [AddCommGroup V] [Module 𝕜 V] {x₀ d x : V},
    x ∈ Set.affineRay 𝕜 x₀ d ↔ ∃ t : 𝕜, 0 ≤ t ∧ x = x₀ + t • d)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Example_1_3_3.lean
Chapter01 Example 1.3.3: the ray
`Set.affineRay 𝕜 x₀ d = {x | ∃ t : 𝕜, 0 ≤ t ∧ x = x₀ + t • d}` is a convex set.
The source states this for `d ≠ 0`, but the convexity argument does not use that hypothesis.
-/
#check (_root_.Set.convex_affineRay :
  ∀ {𝕜 : Type u} [Ring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜]
    {V : Type v} [AddCommGroup V] [Module 𝕜 V] (x₀ d : V),
    Convex 𝕜 (Set.affineRay 𝕜 x₀ d))
