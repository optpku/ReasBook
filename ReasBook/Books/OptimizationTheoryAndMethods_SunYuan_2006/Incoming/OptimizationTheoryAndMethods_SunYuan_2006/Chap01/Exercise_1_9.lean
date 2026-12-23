/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.Gateaux.LineDeriv
import ReasLib.Analysis.Calculus.Gateaux.Counterexample

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_9.lean
Chapter01 Exercise 1.9 (1): the general Fréchet-to-Gateaux implication holds for normed
spaces over a nontrivially normed field. -/
#check (@_root_.gateauxDifferentiableWithinAt_of_hasFDerivAt :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {D : Set E} {F : E → G} {A : E →L[𝕜] G} {x : E},
    IsOpen D → x ∈ D → HasFDerivAt F A x → GateauxDifferentiableOnOpenAt 𝕜 D F x)

/- Chapter01 Exercise 1.9 (3), general form: the converse fails in general, as witnessed
by a Euclidean counterexample. -/
#check (_root_.exists_gateauxDifferentiableAt_not_hasFDerivAt :
  ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1),
    GateauxDifferentiableOnOpenAt ℝ Set.univ F 0 ∧ ¬ DifferentiableAt ℝ F 0)

/- Chapter01 Exercise 1.9 (3), explicit scalar example: the map is zero at the origin
and equals `(x 0)^3 * x 1 / ((x 0)^6 + (x 1)^2)` elsewhere. Its directional derivatives
at zero are all zero, and it is discontinuous there. -/
#check (_root_.gateauxNotFrechetCounterexampleScalar : EuclideanSpace ℝ (Fin 2) → ℝ)

#check (_root_.gateauxCounterexampleScalar_isGateauxDerivativeWithinAt :
  IsGateauxDerivativeWithinAt ℝ Set.univ gateauxNotFrechetCounterexampleScalar 0 0)

#check (_root_.gateauxCounterexampleScalar_gateauxDifferentiableOnOpenAt :
  GateauxDifferentiableOnOpenAt ℝ Set.univ gateauxNotFrechetCounterexampleScalar 0)

/- Along the cubic path `(u, u³)`, the scalar map takes the value `1 / 2` for `u ≠ 0`. -/
#check (@_root_.gateauxCounterexampleScalar_path_eq_half :
  ∀ {u : ℝ}, u ≠ 0 →
    gateauxNotFrechetCounterexampleScalar (gateauxCounterexampleCubicPath u) = (1 / 2 : ℝ))

#check (_root_.gateauxCounterexampleScalar_not_continuousAt :
  ¬ ContinuousAt gateauxNotFrechetCounterexampleScalar 0)

#check (_root_.gateauxCounterexampleScalar_not_differentiableAt :
  ¬ DifferentiableAt ℝ gateauxNotFrechetCounterexampleScalar 0)
