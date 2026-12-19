/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.Gateaux.LineDeriv

universe u v w

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_27.lean
Specializing the normed spaces to Euclidean spaces over ℝ recovers the book's
ℝⁿ → ℝᵐ definition. For every direction d, `HasLineDerivWithinAt` takes the
scalar derivative at zero on the preimage of D under α ↦ x + α • d. When D is
open and contains x, this preimage contains a neighborhood of zero, so the
real directional condition is the two-sided limit
`lim α → 0, ‖α‖⁻¹ * ‖f (x + α • d) - f x - α • A d‖ = 0`.
-/
#check (_root_.GateauxDifferentiableOnOpenAt :
  ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜] {E : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G],
    Set E → (E → G) → E → Prop)

#check (_root_.IsGateauxDerivativeWithinAt :
  ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜] {E : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G],
    Set E → (E → G) → E → (E →L[𝕜] G) → Prop)

#check (_root_.IsGateauxDerivativeWithinAt.iff_forall_hasLineDerivWithinAt :
  ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜] {E : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D : Set E} {f : E → G} {x : E} {A : E →L[𝕜] G},
    IsGateauxDerivativeWithinAt 𝕜 D f x A ↔
      ∀ d : E, HasLineDerivWithinAt 𝕜 f (A d) D x d)

#check (_root_.gateauxDifferentiableOnOpenAt_iff :
  ∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜] {E : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D : Set E} {f : E → G} {x : E},
    GateauxDifferentiableOnOpenAt 𝕜 D f x ↔
      IsOpen D ∧ x ∈ D ∧ ∃ A : E →L[𝕜] G, IsGateauxDerivativeWithinAt 𝕜 D f x A)
