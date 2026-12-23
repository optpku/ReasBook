/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_3_1

import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import ReasLib.Analysis.Convex.PolarSet.LogBarrier
import ReasLib.Analysis.Convex.SelfConcordance.Slice

open scoped Gradient

noncomputable section

/-- Helper for Theorem 5.4.2.2: the source-facing ambient owner for the universal barrier formula,
written directly in the explicit `if x ∈ interior Q then c₁ * log V(x) else 0` normal form used by
the pointwise slice argument. -/
def explicitUniversalBarrierAmbient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (c₁ : ℝ) (Q : Set E) :
    E → ℝ :=
  fun x ↦
    @dite ℝ (x ∈ interior Q) (Classical.propDecidable _)
      (fun hx ↦ c₁ * Real.log (universalBarrierVolume Q ⟨x, hx⟩)) (fun _ ↦ 0)

/-- Helper for Theorem 5.4.2.2: on `interior Q`, the explicit ambient owner reduces to the scaled
log-volume branch. -/
@[simp] theorem explicitUniversalBarrierAmbient_eq_log_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c₁ : ℝ} {Q : Set E} {x : E} (hx : x ∈ interior Q) :
    explicitUniversalBarrierAmbient c₁ Q x =
      c₁ * Real.log (universalBarrierVolume Q ⟨x, hx⟩) := by
  -- On the domain, the source-facing ambient owner takes its intended log-volume branch.
  simp [explicitUniversalBarrierAmbient, hx]

/-- Helper for Theorem 5.4.2.2: outside `interior Q`, the explicit ambient owner is the zero
extension used only to totalize the source formula. -/
@[simp] theorem explicitUniversalBarrierAmbient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c₁ : ℝ} {Q : Set E} {x : E} (hx : x ∉ interior Q) :
    explicitUniversalBarrierAmbient c₁ Q x = 0 := by
  -- Off the domain, the source-facing ambient owner is exactly the totalizing zero branch.
  simp [explicitUniversalBarrierAmbient, hx]

/-- Helper for Theorem 5.4.2.2: pointwise `C³` data on the open domain `interior Q` upgrades
directly to `ContDiffOn ℝ 3`. -/
theorem explicitUniversalBarrierAmbient_contDiffOn_of_pointwiseData
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} {c₁ : ℝ}
    (hcontAt :
      ∀ x ∈ interior Q, ContDiffAt ℝ 3 (explicitUniversalBarrierAmbient c₁ Q) x) :
    ContDiffOn ℝ 3 (explicitUniversalBarrierAmbient c₁ Q) (interior Q) := by
  -- The interior is open, so pointwise `C³` control is exactly the `ContDiffOn` owner.
  exact (isOpen_interior.contDiffOn_iff).2 hcontAt

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : E → ℝ} {Q : Set E} {c₁ : ℝ} {x u : E}

/- A `C²` scalar field has a differentiable gradient at the base point by transporting
the Fréchet derivative through the Riesz isomorphism. -/
#check (_root_.ContDiffAt.differentiableAt_gradient_of_two (f := F) (x := x) :
  ContDiffAt ℝ 2 F x → DifferentiableAt ℝ (∇ F) x)

/- The first three scalar slice derivatives at zero give the gradient pairing, the Hessian
quadratic form, and the third directional derivative. -/
#check (_root_.directionalSliceDerivativesAtZero_eq_ambientOwners (F := F) (x := x) (u := u) :
  ContDiffAt ℝ 3 F x →
    deriv (directionalSlice F x u) 0 = inner ℝ (∇ F x) u ∧
      iteratedDeriv 2 (directionalSlice F x u) 0 = inner ℝ u (hessian F x u) ∧
      iteratedDeriv 3 (directionalSlice F x u) 0 = thirdDirectionalDerivative F x u)

/- Near zero, the explicit ambient formula takes its log-volume branch along the affine line
through an interior point. -/
#check (_root_.universalBarrierAmbient_eventually_eq_log_volume (c₁ := c₁) (Q := Q) (x := x) :
  x ∈ interior Q → ∀ u : E, ∀ᶠ t : ℝ in nhds (0 : ℝ),
    ∃ hxt : x + t • u ∈ interior Q,
      explicitUniversalBarrierAmbient c₁ Q (x + t • u) =
        c₁ * Real.log (universalBarrierVolume Q ⟨x + t • u, hxt⟩))

end

/-- Helper for Theorem 5.4.2.2: a one-dimensional barrier witness on `Set.Ioo (-ε) ε` supplies
the scalar `C³` data and pointwise Hessian/third-derivative/barrier inequalities at `0`. -/
theorem slicePointwiseCoreAtZero_of_barrierOnInterval
    {ε : ℝ} (hεpos : 0 < ε) {ν : NNReal} {ψ : ℝ → ℝ}
    (hbarrier : IsSelfConcordantBarrierOnWith (Set.Ioo (-ε) ε) ν ψ) :
    ContDiffAt ℝ 3 ψ 0 ∧
      0 ≤ iteratedDeriv 2 ψ 0 ∧
      |iteratedDeriv 3 ψ 0| ≤ 2 * (Real.sqrt (iteratedDeriv 2 ψ 0)) ^ (3 : ℕ) ∧
      (deriv ψ 0) ^ (2 : ℕ) ≤ (ν : ℝ) * iteratedDeriv 2 ψ 0 := by
  exact ConvexAnalysis.IsSelfConcordantBarrierOnWith.deriv_bounds_at_zero hεpos
    (IsSelfConcordantBarrierOnWith.iff_canonical.mp hbarrier)

/-- Helper for Theorem 5.4.2.2: pointwise `ContDiffAt` and scalar directional-slice inequalities
package directly into the ambient explicit universal-barrier pointwise core. -/
theorem explicitUniversalBarrierAmbient_pointwiseCore_of_contDiffAtAndSliceData
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} {c₁ : ℝ} {ν : NNReal}
    (hcontAt :
      ∀ x ∈ interior Q, ContDiffAt ℝ 3 (explicitUniversalBarrierAmbient c₁ Q) x)
    (hslice :
      ∀ x ∈ interior Q, ∀ u,
        let φ := directionalSlice (explicitUniversalBarrierAmbient c₁ Q) x u
        0 ≤ iteratedDeriv 2 φ 0 ∧
          |iteratedDeriv 3 φ 0| ≤ 2 * (Real.sqrt (iteratedDeriv 2 φ 0)) ^ (3 : ℕ) ∧
          (deriv φ 0) ^ (2 : ℕ) ≤ (ν : ℝ) * iteratedDeriv 2 φ 0) :
    ContDiffOn ℝ 3 (explicitUniversalBarrierAmbient c₁ Q) (interior Q) ∧
      (∀ x ∈ interior Q, ∀ u,
        0 ≤ inner ℝ u (hessian (explicitUniversalBarrierAmbient c₁ Q) x u)) ∧
      (∀ x ∈ interior Q, ∀ u,
        |thirdDirectionalDerivative (explicitUniversalBarrierAmbient c₁ Q) x u| ≤
          2 * hessianLocalNorm (explicitUniversalBarrierAmbient c₁ Q) x u ^ (3 : ℕ)) ∧
      (∀ x ∈ interior Q, ∀ u,
        (inner ℝ (∇ (explicitUniversalBarrierAmbient c₁ Q) x) u) ^ (2 : ℕ) ≤
          (ν : ℝ) * inner ℝ u (hessian (explicitUniversalBarrierAmbient c₁ Q) x u)) := by
  exact ConvexAnalysis.pointwise_bounds_of_directionalSlice_bounds isOpen_interior hcontAt hslice

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_2_2/CoreTransport.lean:
Theorem 5.4.2.2, directional-slice transport for the universal barrier. See the author and
project attribution at the head of this file. -/
/-- For the explicit ambient universal barrier, pointwise `C³` regularity on the interior
and interval-local barrier witnesses along directional slices imply `C³` regularity on the
interior and the Hessian, cubic local-norm, and gradient-square bounds. -/
theorem explicitUniversalBarrierAmbient.pointwiseCore_of_barrierSlices
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} {c₁ : ℝ} {ν : NNReal}
    (hcontAt :
      ∀ x ∈ interior Q, ContDiffAt ℝ 3 (explicitUniversalBarrierAmbient c₁ Q) x)
    (hsliceBarrier :
      ∀ x ∈ interior Q, ∀ u,
        ∃ ε > 0, ∃ ψ : ℝ → ℝ,
          directionalSlice (explicitUniversalBarrierAmbient c₁ Q) x u =ᶠ[nhds (0 : ℝ)] ψ ∧
          IsSelfConcordantBarrierOnWith (Set.Ioo (-ε) ε) ν ψ) :
    ContDiffOn ℝ 3 (explicitUniversalBarrierAmbient c₁ Q) (interior Q) ∧
      (∀ x ∈ interior Q, ∀ u,
        0 ≤ inner ℝ u (hessian (explicitUniversalBarrierAmbient c₁ Q) x u)) ∧
      (∀ x ∈ interior Q, ∀ u,
        |thirdDirectionalDerivative (explicitUniversalBarrierAmbient c₁ Q) x u| ≤
          2 * hessianLocalNorm (explicitUniversalBarrierAmbient c₁ Q) x u ^ (3 : ℕ)) ∧
      (∀ x ∈ interior Q, ∀ u,
        (inner ℝ (∇ (explicitUniversalBarrierAmbient c₁ Q) x) u) ^ (2 : ℕ) ≤
          (ν : ℝ) * inner ℝ u (hessian (explicitUniversalBarrierAmbient c₁ Q) x u)) := by
  apply ConvexAnalysis.pointwise_bounds_of_directionalSlice_barriers isOpen_interior hcontAt
  intro x hx u
  obtain ⟨ε, hεpos, ψ, heq, hbarrier⟩ := hsliceBarrier x hx u
  exact ⟨ε, hεpos, ψ, heq, IsSelfConcordantBarrierOnWith.iff_canonical.mp hbarrier⟩
