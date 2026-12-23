/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.TangentCone
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

open Filter
open scoped Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-
Definition 1.4.9 is source-facing: it names the unit tangent directions to a level set.

Primary domain:
- tangent-cone geometry for level sets in real normed spaces.

Relevant owner-style declarations sampled before refinement:
- `posTangentConeAt`
- `mem_tangentConeAt_of_seq`
- `mem_tangentConeAt_iff_exists_seq`
- `mem_sphere_zero_iff_norm`

Owner abstraction:
- `posTangentConeAt`

Primitive data:
- the function `f`
- the base point `xbar`

Derived API:
- the tangent directions as the unit-sphere part of the owner cone to the level set
- the normalized-secant characterization of membership

The directions are defined in the tangent-cone owner as the intersection of the positive cone
and the unit sphere.

Source/core/bridge triage:
- source-facing: the unit tangent directions to the level set of `f` through `xbar`
- core/canonical: `posTangentConeAt (f ⁻¹' {f xbar}) xbar`
- bridge/view: the normalized-secant sequence characterization of membership
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_9.lean
The directions tangent to the level set of `f` through `xbar` are the unit vectors in the
positive tangent cone to `f ⁻¹' {f xbar}` at `xbar`. -/
#check (_root_.levelSetTangentDirections : (E → ℝ) → E → Set E)

#check (_root_.mem_levelSetTangentDirections_iff :
  ∀ {f : E → ℝ} {xbar s : E},
    s ∈ levelSetTangentDirections f xbar ↔
      s ∈ posTangentConeAt (f ⁻¹' {f xbar}) xbar ∧ ‖s‖ = 1)

#check (_root_.mem_levelSetTangentDirections_iff_exists_secants :
  ∀ {f : E → ℝ} {xbar s : E},
    s ∈ levelSetTangentDirections f xbar ↔
      ∃ y : ℕ → E,
        Tendsto y atTop (𝓝 xbar) ∧
        (∀ k : ℕ, y k ≠ xbar) ∧
        (∀ k : ℕ, y k ∈ f ⁻¹' {f xbar}) ∧
        Tendsto (fun k ↦ ‖y k - xbar‖⁻¹ • (y k - xbar)) atTop (𝓝 s))
