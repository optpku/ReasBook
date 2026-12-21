/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
module

public import DFPWolfe.AdaptivePolar.Convergence.Planar
public import DFPWolfe.AdaptivePolar.Finite.Cutoff

/-!
# Section 5.2. Finite interpolation, Hessian bounds and convergence
-/

@[expose] public section
noncomputable section

open Filter
open scoped Matrix Topology ContDiff

namespace DFPWolfe.AdaptivePolar

namespace FiniteExperiment

variable {ι : Type*} [Fintype ι]

/-- sec:finite-comparison. The finite interpolant with the quintic cutoff,
centers `x`, support radii `σ` and affine coefficients `a`. -/
def interpolant (x : ι → EuclideanSpace ℝ (Fin 2)) (σ : ι → ℝ)
    (a : ι → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 * ‖y‖ ^ 2 + ∑ i, patch (a i) (σ i) (y - x i)

variable (x : ι → EuclideanSpace ℝ (Fin 2)) {σ : ι → ℝ}
  (a : ι → EuclideanSpace ℝ (Fin 2))

/-- sec:finite-comparison. The finite sum is `C²` for arbitrary positive
support radii. -/
theorem interpolantSmooth (hσ : ∀ i, 0 < σ i) : ContDiff ℝ 2 (interpolant x σ a) := by
  apply (contDiff_const.mul (contDiff_norm_sq ℝ)).add
  apply ContDiff.sum
  intro i _
  exact (patchSmooth (a i) (hσ i)).comp (contDiff_id.sub contDiff_const)

/-- Helper for sec:finite-comparison. Translation of the input of a
differentiable map preserves the derivative at the translated point. -/
private theorem translateDerivative {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {y c : E} {L : E →L[ℝ] F} (h : HasFDerivAt f L (y - c)) :
    HasFDerivAt (fun z ↦ f (z - c)) L y := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const c
  have hd := h.comp y ht
  exact hd

/-- Helper for sec:finite-comparison. The derivative of the quadratic
background is the dual of its argument. -/
private theorem quadraticDerivative (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w ↦ 1 / 2 * ‖w‖ ^ 2) (innerSL ℝ y) y := by
  apply ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.const_mul (1 / 2 : ℝ)).congr_fderiv
  ext v
  simp only [id_eq, smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- sec:finite-comparison. The gradient is the identity plus the translated
gradients of the individual corrections. -/
theorem interpolantGradient (hσ : ∀ i, 0 < σ i) (y : EuclideanSpace ℝ (Fin 2)) :
    gradient (interpolant x σ a) y =
      y + ∑ i, gradient (patch (a i) (σ i)) (y - x i) := by
  have h (i : ι) : HasFDerivAt (fun z ↦ patch (a i) (σ i) (z - x i))
      (innerSL ℝ (gradient (patch (a i) (σ i)) (y - x i))) y := by
    apply translateDerivative
    have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
    exact ((patchSmooth (a i) (hσ i)).differentiable hn _).hasGradientAt.hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ h i)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  apply ((quadraticDerivative y).fun_add hs).congr_fderiv
  ext v
  simp only [add_apply, sum_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    inner_add_left, sum_inner]

/-- sec:finite-comparison. The Hessian is the identity plus the translated
Hessians of the individual corrections. -/
theorem interpolantHessian (hσ : ∀ i, 0 < σ i) (y : EuclideanSpace ℝ (Fin 2)) :
    hessian (interpolant x σ a) y =
      1 + ∑ i, hessian (patch (a i) (σ i)) (y - x i) := by
  have h (i : ι) : HasFDerivAt (fun z ↦ gradient (patch (a i) (σ i)) (z - x i))
      (hessian (patch (a i) (σ i)) (y - x i)) y := by
    apply translateDerivative
    rw [patchHessian (a i) (hσ i)]
    exact patchDerivative _ (hσ i) _
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ h i)
  rw [hessian_def, funext (interpolantGradient x a hσ)]
  exact ((hasFDerivAt_id (𝕜 := ℝ) y).fun_add hs).fderiv

/-- sec:finite-comparison. The Hessian of every finite interpolant with
positive radii is globally Lipschitz. No disjointness condition is needed. -/
theorem interpolantLipschitz (hσ : ∀ i, 0 < σ i) :
    ∃ K, LipschitzWith K (hessian (interpolant x σ a)) := by
  choose K hK using fun i ↦ patchLipschitz (a i) (hσ i)
  refine ⟨∑ i, K i, LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  rw [interpolantHessian x a hσ, interpolantHessian x a hσ, dist_add_left,
    dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h := (hK i).dist_le_mul (y - x i) (z - x i)
  rwa [dist_sub_right, dist_eq_norm] at h

/-- Helper for sec:finite-comparison. The radius rule gives a strict gap
between any two support disks. -/
def Separated (x : ι → EuclideanSpace ℝ (Fin 2)) (σ : ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → σ i + σ j < dist (x i) (x j)

omit [Fintype ι] in
/-- Helper for sec:finite-comparison. A point in a closed support disk
lies outside every other closed disk. -/
theorem Separated.outside {x : ι → EuclideanSpace ℝ (Fin 2)}
    (hs : Separated x σ) {i j : ι} (hne : j ≠ i)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y - x i‖ ≤ σ i) :
    σ j < ‖y - x j‖ := by
  have h := (hs i j hne.symm).trans_le (dist_triangle (x i) y (x j))
  rw [dist_comm (x i) y, dist_eq_norm, dist_eq_norm] at h
  linarith only [h, hy]

omit [Fintype ι] in
/-- sec:finite-comparison. The closed support disks are pairwise disjoint. -/
theorem Separated.disjoint {x : ι → EuclideanSpace ℝ (Fin 2)} (hs : Separated x σ) :
    Pairwise (fun i j ↦ Disjoint (Metric.closedBall (x i) (σ i))
      (Metric.closedBall (x j) (σ j))) := by
  intro i j hne
  rw [Set.disjoint_left]
  intro y hi hj
  rw [Metric.mem_closedBall, dist_eq_norm] at hi hj
  exact (hs.outside hne.symm hi).not_ge hj

/-- sec:finite-comparison. At each interpolation site the value is
unchanged, the gradient acquires exactly the prescribed correction, and
the Hessian is the identity. -/
theorem centerValues (hσ : ∀ i, 0 < σ i) (hs : Separated x σ) (i : ι) :
    interpolant x σ a (x i) = 1 / 2 * ‖x i‖ ^ 2 ∧
    gradient (interpolant x σ a) (x i) = x i + a i ∧
    hessian (interpolant x σ a) (x i) = 1 := by
  have hcenter : ‖x i - x i‖ ≤ σ i := by
    rw [sub_self, norm_zero]
    exact (hσ i).le
  have hzero (j : ι) (hj : j ≠ i) := exterior (a j) (hσ j) (hs.outside hj hcenter).le
  have hcore : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < σ i / 3 := by
    rw [norm_zero]
    have hp := hσ i
    positivity
  obtain ⟨hg, hh⟩ := gradientCore (a i) (hσ i) hcore
  refine ⟨?_, ?_, ?_⟩
  · rw [interpolant, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ (hzero j hj).1), sub_self, patch, inner_zero_right, mul_zero, add_zero]
  · rw [interpolantGradient x a hσ, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ (hzero j hj).2.1), sub_self, hg]
  · rw [interpolantHessian x a hσ, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ (hzero j hj).2.2), sub_self, hessian_def, hh.fderiv, add_zero]

/-- sec:finite-comparison. Disjoint supports reduce the uniform Hessian
error of the sum to the largest individual ratio. -/
theorem interpolantBound (hσ : ∀ i, 0 < σ i) (hs : Separated x σ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, ‖a i‖ / σ i ≤ B)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖hessian (interpolant x σ a) y - 1‖ ≤ 21 / 2 * B := by
  rw [interpolantHessian x a hσ, add_sub_cancel_left]
  by_cases h : ∃ i, ‖y - x i‖ ≤ σ i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ (exterior (a j) (hσ j) (hs.outside hj hi).le).2.2)]
    apply (patchBound _ (hσ i) _).trans
    apply mul_le_mul_of_nonneg_left (hb i)
    positivity
  push Not at h
  rw [Finset.sum_eq_zero (fun i _ ↦ (exterior (a i) (hσ i) (h i).le).2.2), norm_zero]
  positivity

variable [DecidableEq ι] [Nontrivial ι]

/-- Helper for sec:finite-comparison. There is a second index for
computing the nearest-neighbor distance at each site. -/
theorem otherSites (i : ι) : (Finset.univ.erase i).Nonempty :=
  (Finset.erase_nonempty (Finset.mem_univ i)).mpr Finset.univ_nontrivial

/-- sec:finite-comparison. The support radius is `0.40` times the distance
to the nearest other interpolation site. -/
def width (i : ι) : ℝ :=
  0.40 * (Finset.univ.erase i).inf' (otherSites i) (fun j ↦ dist (x i) (x j))

/-- Helper for sec:finite-comparison. The prescribed support width is
strictly positive at distinct interpolation sites. -/
theorem width_pos (hx : Function.Injective x) (i : ι) : 0 < width x i := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (otherSites i) (fun j ↦ dist (x i) (x j))
  have hd := dist_pos.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm)
  rw [width, he]
  positivity

/-- Helper for sec:finite-comparison. Each support width is bounded by
the same fraction of the distance to any other site. -/
theorem width_le {i j : ι} (hne : i ≠ j) :
    width x i ≤ 0.40 * dist (x i) (x j) := by
  have hm := Finset.mem_erase_of_ne_of_mem hne.symm (Finset.mem_univ j)
  rw [width]
  apply mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ dist (x i) (x j)) hm)
  norm_num

/-- sec:finite-comparison. Distinct centers alone ensure the separation
required for the Hessian estimate under the prescribed radius rule. -/
theorem widthsSeparated (hx : Function.Injective x) : Separated x (width x) := by
  intro i j hne
  have hi := width_le x hne
  have hj := width_le x hne.symm
  rw [dist_comm] at hj
  linarith only [hi, hj, dist_pos.mpr (hx.ne hne)]

/-- Helper for sec:finite-comparison. The gradient change prescribed by
the scalar multipliers at the finite set of centers. -/
def coefficient (ζ : ι → ℝ) (i : ι) : EuclideanSpace ℝ (Fin 2) :=
  (ζ i - 1) • x i

/-- sec:finite-comparison. The objective in the original coordinates of
the finite experiment. -/
def objective (ζ : ι → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  interpolant x (width x) (coefficient x ζ)

/-- sec:finite-comparison. The value, gradient and Hessian realized at
each site of the finite trajectory. -/
theorem objectiveCenters (ζ : ι → ℝ) (hx : Function.Injective x) (i : ι) :
    objective x ζ (x i) = 1 / 2 * ‖x i‖ ^ 2 ∧
    gradient (objective x ζ) (x i) = ζ i • x i ∧
    hessian (objective x ζ) (x i) = 1 := by
  obtain ⟨hv, hg, hh⟩ := centerValues x (coefficient x ζ) (width_pos x hx) (widthsSeparated x hx) i
  refine ⟨hv, ?_, hh⟩
  rw [objective, hg, coefficient, sub_smul, one_smul, add_sub_cancel]

/-- Helper for eq:finite-interpolant. With the prescribed nearest-neighbor
width, the coefficient test is equivalent to squared pairwise inequalities.
For rational sites and multipliers the latter need no square roots. -/
theorem coefficientBound_iff (ζ : ι → ℝ) (hx : Function.Injective x)
    {B : ℝ} (hB : 0 ≤ B) :
    (∀ i, ‖coefficient x ζ i‖ / width x i ≤ B) ↔
    ∀ i j, i ≠ j → ‖coefficient x ζ i‖ ^ 2 ≤ (B * 0.40) ^ 2 * ‖x i - x j‖ ^ 2 := by
  have hw (i j : ι) : 0 ≤ B * 0.40 * ‖x i - x j‖ := by positivity
  constructor
  · intro h i j hij
    rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (hw i j), mul_assoc, ← dist_eq_norm]
    exact ((div_le_iff₀ (width_pos x hx i)).mp (h i)).trans
      (mul_le_mul_of_nonneg_left (width_le x hij) hB)
  · intro h i
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (otherSites i) (fun j ↦ dist (x i) (x j))
    have hb := h i j (Finset.ne_of_mem_erase hj).symm
    rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (hw i j), mul_assoc, ← dist_eq_norm] at hb
    rw [div_le_iff₀ (width_pos x hx i), width, he]
    exact hb

/-- sec:finite-comparison. A data set satisfying the archived coefficient
bound gives a `C²` strongly convex interpolant with a Lipschitz Hessian.
The numerical coefficient inequality is an explicit input. -/
theorem finiteCertificate (ζ : ι → ℝ) (hx : Function.Injective x)
    (hc : ∀ i, ‖coefficient x ζ i‖ / width x i ≤ 0.07813) :
    let f := objective x ζ
    ContDiff ℝ 2 f ∧ (∃ K, LipschitzWith K (hessian f)) ∧
      (∀ y, ‖hessian f y - 1‖ ≤ 0.820365) ∧
      HasHessianBounds 0.179635 1.820365 f ∧ StrongConvexOn Set.univ 0.179635 f := by
  intro f
  have hσ := width_pos x hx
  have hf : ContDiff ℝ 2 f := interpolantSmooth x (coefficient x ζ) hσ
  have hl : ∃ K, LipschitzWith K (hessian f) := interpolantLipschitz x _ hσ
  have hb : 0 ≤ (0.07813 : ℝ) := by norm_num
  have he : (21 : ℝ) / 2 * 0.07813 = 0.820365 := by norm_num
  have hn (y) : ‖hessian f y - 1‖ ≤ 0.820365 := by
    rw [← he]
    exact interpolantBound x _ hσ (widthsSeparated x hx) hb hc y
  have hh : HasHessianBounds 0.179635 1.820365 f := by
    have h := DFP.Polar.General.Objective.hessianBounds_of_identity_norm hf hn
    norm_num at h ⊢
    exact h
  refine ⟨hf, hl, hn, hh, ?_⟩
  have hp : (0 : ℝ) < 0.179635 := by norm_num
  apply ContDiff.strongConvexOnOfHessianLowerBound f _ hf hp
  intro y v
  simpa only [hessian_def] using ((hh.at y).quadraticForm v).1

/-- sec:finite-comparison. Every Hessian eigenvalue in the original
coordinates belongs to the interval computed from the coefficient bound. -/
theorem eigenvalueBounds (ζ : ι → ℝ) (hx : Function.Injective x)
    (hc : ∀ i, ‖coefficient x ζ i‖ / width x i ≤ 0.07813)
    (y : EuclideanSpace ℝ (Fin 2)) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (hessian (objective x ζ) y).toLinearMap μ) :
    μ ∈ Set.Icc (0.179635 : ℝ) 1.820365 := by
  have hh := (finiteCertificate x ζ hx hc).2.2.2.1
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have he : hessian (objective x ζ) y v = μ • v := hv.apply_eq_smul
  have hb := (hh.at y).quadraticForm v
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at hb
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hv.2)
  exact ⟨(mul_le_mul_iff_left₀ hp).mp hb.1, (mul_le_mul_iff_left₀ hp).mp hb.2⟩

/-- sec:finite-comparison. With the recorded bound on the data, every exact
weak Wolfe DFP orbit converges to the unique minimizer of the interpolant.
The gradient norm tends to zero also when the iteration stops in finite time. -/
theorem finiteConvergence (ζ : ι → ℝ) (hx : Function.Injective x)
    (hc : ∀ i, ‖coefficient x ζ i‖ / width x i ≤ 0.07813)
    {α : ℕ → ℝ} {u g : ℕ → EuclideanSpace ℝ (Fin 2)}
    {H : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {c₁ c₂ : ℝ}
    (horbit : DFP.IsOrbit (objective x ζ) α u g H) (hH : (H 0).PosDef)
    (hw : ∀ k, LineSearch.IsWeakWolfe c₁ c₂ (objective x ζ) (u k) (u (k + 1) - u k)) :
    ∃ z, (∀ y, objective x ζ z ≤ objective x ζ y) ∧
      (∀ y, (∀ w, objective x ζ y ≤ objective x ζ w) → y = z) ∧
      Tendsto u atTop (𝓝 z) ∧ Tendsto (fun k ↦ ‖gradient (objective x ζ) (u k)‖) atTop (𝓝 0) := by
  obtain ⟨hf, ⟨_, hL⟩, _, _, hs⟩ := finiteCertificate x ζ hx hc
  have hp : (0 : ℝ) < 0.179635 := by norm_num
  have hnear := hL.locallyLipschitz.locallyLipschitzOn (s := Set.univ)
  obtain ⟨z, hmin, hu, hcase⟩ := planarConvergenceOfStrongConvex horbit hf hp hs hH hw
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, hnear⟩
  refine ⟨z, hmin, hu, ?_⟩
  rcases hcase with ⟨K, hg, hz, htail⟩ | ⟨_, ht, ht'⟩
  · rw [hz] at hg
    have he : (fun _ : ℕ ↦ z) =ᶠ[atTop] u :=
      (eventually_ge_atTop K).mono fun k hk ↦ (htail k hk).symm
    refine ⟨tendsto_const_nhds.congr' he, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [htail k hk, hg, norm_zero]
  · exact ⟨ht, ht'⟩

end FiniteExperiment

end DFPWolfe.AdaptivePolar
