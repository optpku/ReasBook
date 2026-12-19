/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_3_3.Dual
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_5
import ReasLib.Optimization.Algorithms.Newton.QuadraticPullback
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Residual

/-! # Cubic Newton pairings for an arbitrary positive definite form

The ambient model is pulled back from the intrinsic Hilbert space by
the identity equivalence of the underlying vector spaces. -/

noncomputable section

open LinearMap (BilinForm)
open LinearMap.BilinForm
open scoped PrimalHilbert BInducedNorm CubicNewtonStepNotation Gradient ConstrainedArgmin

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : BilinForm ℝ E} [Fact B.toQuadraticMap.PosDef] {Mf : NNReal} {f : PrimalSpace B → ℝ}

namespace CubicNewtonStep

/-- The change of coordinates keeps all vectors fixed and uses B for the new norm. -/
def toPrimal (B : BilinForm ℝ E) [Fact B.toQuadraticMap.PosDef] : E ≃L[ℝ] PrimalSpace B :=
  (show E ≃ₗ[ℝ] PrimalSpace B from LinearEquiv.refl ℝ E).toContinuousLinearEquiv

/-- Minimizing the model in ambient coordinates gives the cubic minimizer
in the intrinsic Hilbert space. The omitted constant cancels. -/
theorem intrinsic_min {M : ℝ} (step : CubicNewtonStep B f M) (hf : f ∈ C22[Mf])
    (x : PrimalSpace B) :
    (show PrimalSpace B from step x) ∈ argmin[Set.univ]
      (cubicRegularizationQuadraticApproximation f M x) := by
  let e := toPrimal B
  have he (z : PrimalSpace B) :
      cubicNewtonModel B f M x z =
        cubicRegularizationQuadraticApproximation f M x z - f x := by
    have hh : secondOrderTaylorModelAt (f ∘ e) x z = secondOrderTaylorModelAt f x z :=
      e.comp_right_secondOrderTaylorModelAt hf.contDiff x z
    change secondOrderTaylorModelAt (f ∘ e) x z - f x + M / 6 * ‖z - x‖ ^ 3 = _
    rw [hh, cubicRegularizationQuadraticApproximation_apply]
    ring
  refine ⟨Set.mem_univ _, ?_⟩
  apply isMinOn_iff.mpr
  intro z _
  have h : cubicNewtonModel B f M x (step x) ≤ cubicNewtonModel B f M x z :=
    step.isMinOn x (Set.mem_univ z)
  exact (sub_le_sub_iff_right (f x)).mp ((he (step x)).symm.le.trans (h.trans (he z).le))

theorem intrinsic_residual {M : ℝ} (step : CubicNewtonStep B f M) (hf : f ∈ C22[Mf])
    (x : PrimalSpace B) :
    let d := (show PrimalSpace B from step x) - x
    ‖∇ f (step x) + (M / 2 * ‖d‖) • d‖ ≤ (Mf : ℝ) / 2 * ‖d‖ ^ 2 :=
  cubic_step_regularized_gradient_residual_le hf (step.intrinsic_min hf x)

/-- Version with a trial radius, used in the estimating-function induction. -/
theorem pairing_of_radius {M σ ρ : ℝ} (step : CubicNewtonStep B f M) (hf : f ∈ C22[Mf])
    (x : PrimalSpace B) (hM : 0 < M) (hσ : (Mf : ℝ) ≤ σ * M)
    (hr : r[step](x) ≤ ρ) :
    1 / (M * ρ) * ‖∇ f (step x)‖ ^ 2 + (1 - σ ^ 2) / 4 * M * r[step](x) ^ 3 ≤
      inner ℝ (∇ f (step x)) (x - (show PrimalSpace B from step x)) := by
  have h := AcceleratedCubic.pairing_of_ratio (ρ := ρ) hM Mf.coe_nonneg hσ
    (d := (show PrimalSpace B from step x) - x) hr (step.intrinsic_residual hf x)
  rw [neg_sub] at h
  exact h

end CubicNewtonStep

/-- Helper for Lemma 4.3.3: the first lower bound on the gradient pairing is easiest to prove on
the intrinsic carrier `PrimalSpace B`, where the `B`-geometry is the ambient norm. -/
lemma cubicNewtonStep_dualPairing_lower_boundOnPrimalSpace
    (hf :
      letI : NormedAddCommGroup (PrimalSpace B) :=
        LinearMap.BilinForm.instNormedAddCommGroupPrimalSpaceOfFactPosDefRealToQuadraticMap B
      letI : NormedSpace ℝ (PrimalSpace B) :=
        LinearMap.BilinForm.instNormedSpaceRealPrimalSpace B
      (f : PrimalSpace B → ℝ) ∈ C22[(Mf : NNReal)])
    {M : ℝ} (step : CubicNewtonStep B f M)
    (hM : 0 < M)
    (x : PrimalSpace B) :
    (fderiv ℝ f (step x)) (x - (show PrimalSpace B from step x)) ≥
      (1 / (M * r[step](x))) *
          ‖(fderiv ℝ f (step x)).toLinearMap‖[B,*] ^ (2 : ℕ) +
        ((M ^ (2 : ℕ) - (Mf : ℝ) ^ (2 : ℕ)) / (4 * M)) *
          (r[step](x)) ^ (3 : ℕ) := by
  have h := AcceleratedCubic.pairing (ρ := r[step](x)) hM
    (d := (show PrimalSpace B from step x) - x) le_rfl (step.intrinsic_residual hf x)
  rw [neg_sub] at h
  have he : InnerProductSpace.toDual ℝ (PrimalSpace B) (∇ f (step x)) =
      fderiv ℝ f (step x) := by
    unfold gradient
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [← LinearMap.BilinForm.strongDualNorm_eq_bDualNormOnPrimalSpace, ← he,
    LinearIsometryEquiv.norm_map]
  exact h

lemma cubicNewtonStep_dualPairing_lower_bound
    (hf :
      letI : NormedAddCommGroup (PrimalSpace B) :=
        LinearMap.BilinForm.instNormedAddCommGroupPrimalSpaceOfFactPosDefRealToQuadraticMap B
      letI : NormedSpace ℝ (PrimalSpace B) :=
        LinearMap.BilinForm.instNormedSpaceRealPrimalSpace B
      (f : PrimalSpace B → ℝ) ∈ C22[(Mf : NNReal)])
    {M : ℝ} (step : CubicNewtonStep B f M)
    (hM : 0 < M)
    (x : PrimalSpace B) :
    let g := fderiv ℝ f (step x)
    g (x - (show PrimalSpace B from step x)) ≥
      (1 / (M * r[step](x))) *
          ‖(g).toLinearMap‖[B,*] ^ (2 : ℕ) +
        ((M ^ (2 : ℕ) - (Mf : ℝ) ^ (2 : ℕ)) / (4 * M)) *
          (r[step](x)) ^ (3 : ℕ) := by
  -- This is exactly the intrinsic `PrimalSpace B` lower bound already proved above.
  simpa using cubicNewtonStep_dualPairing_lower_boundOnPrimalSpace hf step hM x

-- Proof sketch: start from `cubicNewtonStep_dualPairing_lower_bound`, use the hypothesis
-- `M ≥ M_f / σ` in the equivalent form `M_f ≤ σ M`, and simplify the cubic coefficient
-- `((M² - M_f²) / (4M))` to `((1 - σ²) / 4) M`.
/-- Lemma 4.3.3 (2): if `σ ∈ (0, 1]` and `M ≥ M_f / σ`, then the cubic correction in the lower
bound can be replaced by `((1 - σ²) / 4) M r_M(x)^3`. -/
lemma cubicNewtonStep_dualPairing_lower_bound_of_sigma
    (hf :
      letI : NormedAddCommGroup (PrimalSpace B) :=
        LinearMap.BilinForm.instNormedAddCommGroupPrimalSpaceOfFactPosDefRealToQuadraticMap B
      letI : NormedSpace ℝ (PrimalSpace B) :=
        LinearMap.BilinForm.instNormedSpaceRealPrimalSpace B
      (f : PrimalSpace B → ℝ) ∈ C22[(Mf : NNReal)])
    {M : ℝ} (step : CubicNewtonStep B f M)
    (hM : 0 < M)
    {σ : ℝ}
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1)
    (hMσ : M ≥ (1 / σ) * (Mf : ℝ))
    (x : PrimalSpace B) :
    let g := fderiv ℝ f (step x)
    g (x - (show PrimalSpace B from step x)) ≥
      (1 / (M * r[step](x))) *
          ‖(g).toLinearMap‖[B,*] ^ (2 : ℕ) +
        ((1 - σ ^ (2 : ℕ)) / 4 : ℝ) * M * (r[step](x)) ^ (3 : ℕ) := by
  have hbase := cubicNewtonStep_dualPairing_lower_bound hf step hM x
  have hcoeff :
      ((1 - σ ^ (2 : ℕ)) / 4 : ℝ) * M ≤
        (M ^ (2 : ℕ) - (Mf : ℝ) ^ (2 : ℕ)) / (4 * M) :=
    sigma_cubic_coefficient_lower_bound (Mf := Mf) hσ hMσ hM
  -- Replace the cubic coefficient by the smaller sigma-dependent one.
  dsimp at hbase ⊢
  have hrad : 0 ≤ r[step](x) := by
    rw [CubicNewtonStep.residual_apply]
    exact Real.sqrt_nonneg _
  have hrad_nonneg : 0 ≤ (r[step](x)) ^ (3 : ℕ) := by
    exact pow_nonneg hrad 3
  have hterm :
      (1 / (M * r[step](x))) * ‖(fderiv ℝ f (step x)).toLinearMap‖[B,*] ^ (2 : ℕ) +
          ((1 - σ ^ (2 : ℕ)) / 4 : ℝ) * M * (r[step](x)) ^ (3 : ℕ)
        ≤
        (1 / (M * r[step](x))) * ‖(fderiv ℝ f (step x)).toLinearMap‖[B,*] ^ (2 : ℕ) +
          ((M ^ (2 : ℕ) - (Mf : ℝ) ^ (2 : ℕ)) / (4 * M)) * (r[step](x)) ^ (3 : ℕ) := by
    gcongr
  exact hterm.trans hbase
