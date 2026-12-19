/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_6_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_5
import ReasLib.Analysis.Convex.ConeCompositionBarrier.SecondDerivative

universe u v w

/- Theorem 5.4.6.11 lies in the subsection's slice-level second-directional-derivative domain.

Canonical declarations:
* `coneCompositionBarrier` is the composed barrier.
* `compositionPotential_secondDirectionalDerivative_eq_sigmaSum` gives the curvature of
  the fixed-`z` composition potential.
* `secondDirectionalDerivative` gives the directional derivative of order two.
* `ConvexAnalysis.sigmaThree` is the squared Hessian local norm of the barrier direction.

Source/core/bridge triage:
* source-facing: the second-derivative formula and lower bound for the fixed-`z` slice
  `x' ↦ coneCompositionBarrier F Φ ξ β (x', z)`;
* core/canonical: `secondDirectionalDerivative`;
* bridge/view: the additive slice decomposition of `coneCompositionBarrier` together with the
  upstream identity `Δ₂ = σ₁ + σ₂`.

Primitive data:
* the standard self-concordance owner for `F` at `x`, used to identify the barrier part of the
  second derivative with `sigmaThree F x h`;
* the `C²` hypotheses on `ξ` and `Φ`, used by the upstream composition-potential owner;
* the parameter bound `1 ≤ β` for the lower bound.

Derived API:
* the slice decomposition
  `secondDirectionalDerivative (fun x' ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
    secondDirectionalDerivative (fun x' ↦ compositionPotential Φ ξ (x', z)) x h + β^3 σ₃`;
* the rewritten equality
  `D₂ = compositionPotentialSigmaOne Φ ξ x z h + compositionPotentialSigmaTwo Φ ξ x z h + β^3 σ₃`;
* the lower bound
  `compositionPotentialSigmaOne Φ ξ x z h + compositionPotentialSigmaTwo Φ ξ x z h + β^2 σ₃ ≤ D₂`.

These laws differentiate the fixed-`z` slice along `h`. The potential term uses the
coordinatewise L² Hessian and the gradient of the first-coordinate slice. The ordinary
product `C²` assumption supplies the L² regularity through the coordinate equivalence.
At self-concordance constant one, `IsSelfConcordantOnWith.iff_canonical` identifies the
legacy hypothesis with `ConvexAnalysis.IsStandardSelfConcordantOn`.

Additivity on the `C²` line slices splits the derivative into the potential term and
`β^3 D₂(F)`. The positive semidefinite Hessian of `F` identifies `D₂(F)` with `σ₃`.
Substituting `Δ₂ = σ₁ + σ₂` gives the stated equality. For `β ≥ 1`, the nonnegativity
of `σ₃` lets us replace its coefficient `β^3` by `β^2` for the lower bound. -/

#check (@_root_.ConvexAnalysis.coneBarrier_slice_d2_eq_potential_add_sigmaThree :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
    (x : E₁) (z : E₃) (h : E₁) {dom : Set E₁},
    ConvexAnalysis.IsStandardSelfConcordantOn dom F → x ∈ dom →
    ContDiffAt ℝ 2 ξ x → ContDiffAt ℝ 2 Φ (ξ x, z) →
    secondDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
      secondDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x h +
        (β : ℝ) ^ 3 * ConvexAnalysis.sigmaThree F x h)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_11.lean
For the fixed-`z` slice of the composed barrier, the second directional derivative
is `D₂ = σ₁ + σ₂ + β^3 σ₃`. -/
#check (@_root_.ConvexAnalysis.coneBarrier_slice_d2_eq_sigmaSum :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
    (x : E₁) (z : E₃) (h : E₁) {dom : Set E₁},
    ConvexAnalysis.IsStandardSelfConcordantOn dom F → x ∈ dom →
    ContDiffAt ℝ 2 ξ x → ContDiffAt ℝ 2 Φ (ξ x, z) →
    secondDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
      compositionPotentialSigmaOne Φ ξ x z h +
        compositionPotentialSigmaTwo Φ ξ x z h +
        (β : ℝ) ^ 3 * ConvexAnalysis.sigmaThree F x h)

#check (@_root_.ConvexAnalysis.coneBarrier_slice_d2_ge_sigmaSum_add_betaSq_sigmaThree :
  ∀ {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
    (x : E₁) (z : E₃) (h : E₁) {dom : Set E₁},
    ConvexAnalysis.IsStandardSelfConcordantOn dom F → x ∈ dom →
    ContDiffAt ℝ 2 ξ x → ContDiffAt ℝ 2 Φ (ξ x, z) →
    1 ≤ β →
    compositionPotentialSigmaOne Φ ξ x z h +
        compositionPotentialSigmaTwo Φ ξ x z h +
        (β : ℝ) ^ 2 * ConvexAnalysis.sigmaThree F x h ≤
      secondDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h)
