/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.RunBounds
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_2
import ReasLib.Optimization.QuasiNewton.Wolfe
import ReasLib.Optimization.QuasiNewton.ExactLineSearch
import ReasLib.Optimization.QuasiNewton.ScaledSecant

/-!
# Scaling by the inverse square root of the limiting Hessian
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

abbrev G := h.hessian h.xStar

theorem c2 : ContDiffAt ℝ 2 f h.xStar :=
  h.contDiffOn.contDiffAt (Filter.mem_of_superset (Metric.ball_mem_nhds _ h.ε_pos)
    h.ball_subset_domain)

theorem grad_zero : gradient f h.xStar = 0 :=
  by rw [gradient, IsLocalMin.fderiv_eq_zero h.isLocalMin, map_zero]

theorem grad_strict : HasStrictFDerivAt (gradient f) (act (G h)) h.xStar := by
  have hc := (restrictedBroyden_gradientContDiffOnBall_local f D h).contDiffAt
    (Metric.ball_mem_nhds _ h.ε_pos)
  have ht := hc.hasStrictFDerivAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  rw [(h.hessian_hasFDerivAt _ h.xStar_mem).fderiv] at ht
  exact ht

theorem quadratic (u : V) : h.m * ‖u‖ ^ 2 ≤ ⟪u,act (G h) u⟫ := by
  have hu := h.uniform_convex _ h.xStar_mem u
  rw [dot_inner] at hu
  exact hu

theorem hessian_pos : (G h).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.isHermitian_iff_isSymmetric]
    have hs := fderivGradient_isSymmetric_of_contDiffAt (c2 h)
    rw [(h.hessian_hasFDerivAt _ h.xStar_mem).fderiv] at hs
    exact hs
  · intro x hx
    let u : V := WithLp.toLp 2 x
    have hn : u ≠ 0 := by simpa [u]
    have hh := (mul_pos h.m_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))).trans_le
      (h.uniform_convex _ h.xStar_mem u)
    simpa [u, G, Matrix.toEuclideanLin_apply] using hh

open scoped MatrixOrder in
theorem exists_scaling :
    ∃ T : M, IsUnit T ∧ ∀ u v : V, ⟪T.toEuclideanLin ((G h).toEuclideanLin u),
      T.toEuclideanLin v⟫ = ⟪u,v⟫ := by
  let T := CFC.sqrt (G h)⁻¹
  have hg := hessian_pos h
  have ht : T * T = (G h)⁻¹ := CFC.sqrt_mul_sqrt_self _ hg.inv.posSemidef.nonneg
  have hu : IsUnit (T * T) := ht.symm ▸ hg.inv.isUnit
  have hs := (Matrix.isHermitian_iff_isSymmetric.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G h)⁻¹)).isHermitian)
  refine ⟨T,isUnit_of_mul_isUnit_left hu,fun u v => ?_⟩
  rw [← hs (T.toEuclideanLin ((G h).toEuclideanLin u)) v, ← mul_apply,
    ht, ← mul_apply, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)]
  simp

def radius (k : ℕ) := max ‖A.x k - h.xStar‖ ‖A.x (k+1) - h.xStar‖

theorem radius_bound (hs : Search A) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, c * radius h A k ^ 2 ≤ gap h A k := by
  obtain ⟨c,hc,hx⟩ := exists_pos_mul_distSq_le_suboptimality_onDomain f D h
  refine ⟨c,hc, fun k => ?_⟩
  unfold radius
  rcases le_total ‖A.x k - h.xStar‖ ‖A.x (k+1) - h.xStar‖ with hle|hle
  · rw [max_eq_right hle]
    exact (hx _ (A.iterates_mem _)).trans (gap_mono h A hs k)
  · rw [max_eq_left hle]
    exact hx _ (A.iterates_mem _)

theorem secant_error_near (k : ℕ) (hr : radius h A k < h.ε) :
    ‖y A k - (G h).toEuclideanLin (s A k)‖ ≤
      max h.γ 0 * radius h A k * ‖s A k‖ := by
  let U := Metric.closedBall h.xStar (radius h A k)
  have hU : U ⊆ Metric.ball h.xStar h.ε := Metric.closedBall_subset_ball hr
  have hx : A.x k ∈ U := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_left _ _
  have hx' : A.x (k+1) ∈ U := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_max_right _ _
  have hb (x) (hX : x ∈ U) : ‖act (h.hessian x) - act (G h)‖ ≤ max h.γ 0 * radius h A k := by
    have hh := h.hessian_lipschitz h.xStar x (Metric.mem_ball_self h.ε_pos) (hU hX)
    have hle : ‖x - h.xStar‖ ≤ radius h A k := by
      simpa [U, Metric.mem_closedBall, dist_eq_norm] using hX
    change ‖(Matrix.toEuclideanCLM : M ≃⋆ₐ[ℝ] V →L[ℝ] V) (h.hessian x) -
      (Matrix.toEuclideanCLM : M ≃⋆ₐ[ℝ] V →L[ℝ] V) (G h)‖ ≤ _
    rw [← map_sub]
    exact hh.trans (mul_le_mul (le_max_left _ _) hle (norm_nonneg _) (le_max_right _ _))
  have ht := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => gradient f x - act (G h) x)
    (f' := fun x => act (h.hessian x) - act (G h))
    (fun x hX => ((h.hessian_hasFDerivAt x (h.ball_subset_domain (hU hX))).sub
      (act (G h)).hasFDerivAt).hasFDerivWithinAt)
    hb hx hx'
  rw [grad_eq, grad_eq, sub_sub_sub_comm, ← map_sub] at ht
  exact ht

theorem secant_error (hy : BoundedSecants A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖y A k - (G h).toEuclideanLin (s A k)‖ ≤
      C * radius h A k * ‖s A k‖ := by
  obtain ⟨L,hL,hb⟩ := hy
  let C := max (max h.γ 0) ((L + ‖G h‖) / h.ε)
  have hC : max h.γ 0 ≤ C := le_max_left _ _
  refine ⟨C, (le_max_right _ _).trans hC, fun k => ?_⟩
  have hr : 0 ≤ radius h A k := (norm_nonneg _).trans (le_max_left _ _)
  by_cases he : radius h A k < h.ε
  · exact (secant_error_near h A k he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hr) (norm_nonneg _))
  have hbound : L + ‖G h‖ ≤ C * radius h A k :=
    ((div_le_iff₀ h.ε_pos).mp (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (not_lt.mp he) ((le_max_right _ _).trans hC))
  exact (norm_sub_le _ _).trans ((add_le_add (hb k) (action_norm _ _)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))

theorem scaled_error (T : M) (hy : BoundedSecants A) (hs : Search A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k,
      ‖T.toEuclideanLin (y A k) - T.toEuclideanLin ((G h).toEuclideanLin (s A k))‖ ^ 2 /
        d A k ≤ K * gap h A k := by
  obtain ⟨c,hc,hx⟩ := radius_bound h A hs
  obtain ⟨C,hC,he⟩ := secant_error h A hy
  have hm := h.m_pos
  refine ⟨(‖T‖ * C) ^ 2 / (c * h.m), by positivity,fun k => ?_⟩
  rw [← map_sub, div_le_iff₀ (dp A k)]
  have H := (action_norm T (y A k - (G h).toEuclideanLin (s A k))).trans
    (mul_le_mul_of_nonneg_left (he k) (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) H 2).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hm)]
  have hprod := mul_le_mul (hx k) (secant_lower h A k) (by positivity) (gap_nonneg h A k)
  linarith only [mul_le_mul_of_nonneg_left hprod (sq_nonneg (‖T‖ * C))]

end RestrictedBroydenAnalysis

end
