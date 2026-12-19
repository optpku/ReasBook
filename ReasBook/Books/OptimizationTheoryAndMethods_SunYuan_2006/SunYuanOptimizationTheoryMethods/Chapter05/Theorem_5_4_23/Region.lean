/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Directional

/-!
# Step bounds from local data or a globally defined objective
-/

open Filter Topology RestrictedBroydenAmbient Matrix QuasiNewton.Broyden
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace RestrictedBroydenAnalysis

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

variable {D : Set (Point n)} {f : Point n → ℝ}
  (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
  (A : RestrictedBroydenRun D f)

/-- Both forms of the theorem need only one strongly convex region
and a uniform bound for the gradient differences on the realized chords. -/
structure Region : Prop where
  secants : BoundedSecants A
  strong : ∃ U : Set V, StrongConvexOn U h.m f ∧ ∀ k, A.x k ∈ U

theorem local_region (hdecr : ∀ k, f (A.x (k+1)) ≤ f (A.x k))
    (hstart : lowerLevelSetOn D f (A.x 0) ⊆ Metric.ball h.xStar h.ε) : Region h A := by
  have hmono : Antitone (fun k => f (A.x k)) := antitone_nat_of_succ_le hdecr
  have hm (k) : A.x k ∈ Metric.ball h.xStar h.ε :=
    hstart (by rw [mem_lowerLevelSetOn]; exact ⟨A.iterates_mem k, hmono (Nat.zero_le k)⟩)
  refine ⟨?_,_,restrictedBroyden_strongConvexOn_ball f D h,hm⟩
  obtain ⟨L,hL⟩ := restrictedBroyden_gradientLipschitzOnBall_local f D h
  refine ⟨L + 1,by positivity, fun k => ?_⟩
  have ht := hL.dist_le_mul _ (hm (k+1)) _ (hm k)
  rw [grad_eq,grad_eq,dist_eq_norm,dist_eq_norm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- On the whole Euclidean space the sublevel bound puts every
iterate in a common compact ball. No small initial radius is required. -/
theorem global_region (hD : D = Set.univ) (hdecr : ∀ k, f (A.x (k+1)) ≤ f (A.x k)) :
    Region h A := by
  have ho : IsOpen D := hD.symm ▸ isOpen_univ
  have hstrong : StrongConvexOn D h.m f := by
    refine (strongConvexOn_iff_iteratedFDeriv_lower_bound ho h.convex_domain
      h.contDiffOn h.m).mpr ?_
    intro x hx u
    rw [iteratedFDerivDiag_eq_inner_fderivGradient_local (h.contDiffOn.contDiffAt
        (ho.mem_nhds hx)), (h.hessian_hasFDerivAt x hx).fderiv]
    have hu := h.uniform_convex x hx u
    rw [dot_inner] at hu
    exact hu
  refine ⟨?_,D,hstrong,A.iterates_mem⟩
  obtain ⟨c,hc,hx⟩ := exists_pos_mul_distSq_le_suboptimality_onDomain f D h
  let R := Real.sqrt (gap h A 0 / c)
  have hm (k) : A.x k ∈ Metric.closedBall h.xStar R := by
    have hmono : Antitone (fun k => f (A.x k)) := antitone_nat_of_succ_le hdecr
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr ?_)
    unfold gap
    linarith only [hx _ (A.iterates_mem k), hmono (Nat.zero_le k)]
  have hc2 : ContDiff ℝ 2 f := contDiffOn_univ.mp (hD ▸ h.contDiffOn)
  have hc1 : ContDiff ℝ 1 (gradient f) := by
    have ht : ContDiff ℝ 1 (fderiv ℝ f) := hc2.fderiv_right (by norm_num)
    change ContDiff ℝ 1 (fun x => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x))
    exact (InnerProductSpace.toDual ℝ V).symm.contDiff.comp ht
  obtain ⟨L,hL⟩ := (isCompact_closedBall h.xStar R).bddAbove_image
    (hc1.continuous_fderiv (by norm_num)).norm.continuousOn
  refine ⟨|L| + 1, by positivity, fun k => ?_⟩
  have hh := (convex_closedBall h.xStar R).norm_image_sub_le_of_norm_fderiv_le
    (f := gradient f) (𝕜 := ℝ) (fun x _ => hc1.differentiable (by norm_num) x)
    (fun x hx => (hL ⟨x,hx,rfl⟩).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (hm k) (hm (k+1))
  rw [grad_eq,grad_eq] at hh
  exact hh

end RestrictedBroydenAnalysis

end
