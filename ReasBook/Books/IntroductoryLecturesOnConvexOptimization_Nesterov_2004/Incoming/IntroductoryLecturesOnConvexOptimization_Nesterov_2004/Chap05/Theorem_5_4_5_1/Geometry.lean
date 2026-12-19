/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_5_1.Regularity
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_5_6

/-!
# Geometric feasibility and lower bounds for the ellipsoid problems

On bounded sets the linear maps defining inscribed ellipsoids are uniformly
bounded in operator norm. For an enclosing ellipsoid the same bound follows
from the presence of an interior ball in the convex hull of the data.
-/

noncomputable section

namespace EllipsoidBarrier

open Matrix StrictPositiveSemidefiniteCone
open scoped BigOperators Gradient RealInnerProductSpace RealSymmetricMatrixSpace
open MaximumVolumeInscribedEllipsoid

variable {n m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "SymmMat" => 𝕊^n
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

theorem finite_infimum {X : Type*} (p : SetConstrainedMinimizationProblem X)
    (c : ℝ) (hle : ∀ x ∈ p.feasibleSet, c ≤ p x) : p.optimalValue ≠ ⊥ := by
  have h : (c : EReal) ≤ p.optimalValue := by
    rw [p.optimalValue_eq_sInf_image]
    refine le_sInf ?_
    rintro _ ⟨x,hx,rfl⟩
    change (c : EReal) ≤ (p x : EReal)
    exact_mod_cast hle x hx
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h

theorem det_bound (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ M : ℝ, ∀ A : Mat, (∀ u : E, ‖u‖ = 1 → ‖A.toEuclideanLin u‖ ≤ r) → A.det ≤ M := by
  let B : (E →L[ℝ] E) →ₗ[ℝ] Mat :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  have hc := B.continuous_of_finiteDimensional.matrix_det
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) r).bddAbove_image hc.continuousOn
  refine ⟨M, fun A hA => ?_⟩
  let T : E →L[ℝ] E := A.toEuclideanLin.toContinuousLinearMap
  have ht : T ∈ Metric.closedBall (0 : E →L[ℝ] E) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ContinuousLinearMap.opNorm_le_of_unit_norm hr hA
  have hb : B T = A := Matrix.toEuclideanLin.symm_apply_apply A
  exact hM ⟨T, ht, congrArg Matrix.det hb⟩

theorem inscribed_bound {Q : Set E} (hb : Bornology.IsBounded Q) :
    ∃ M : ℝ, ∀ (G : 𝕊^n₊₊) (v : E),
      inscribedEllipsoid G v ⊆ Q → (toMatrix G).det ≤ M := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  obtain ⟨M,hM⟩ := det_bound n (|R| + |R|) (by positivity)
  refine ⟨M,fun G v h => hM _ ?_⟩
  intro u hu
  have hv : v ∈ Q := h ⟨0, by simp, by simp⟩
  have hw : v + (toMatrix G).toEuclideanLin u ∈ Q := h ⟨u,hu.le,rfl⟩
  have hn := norm_sub_le (v + (toMatrix G).toEuclideanLin u) v
  rw [add_sub_cancel_left] at hn
  exact hn.trans (add_le_add ((hR _ hw).trans (le_abs_self _)) ((hR _ hv).trans (le_abs_self _)))

open scoped MatrixOrder in
theorem sqrt_shape (H : 𝕊^n₊₊) :
    ∃ G : 𝕊^n₊₊, toMatrix G * toMatrix G = toMatrix H := by
  let B := CFC.sqrt (toMatrix H)
  have hH : (toMatrix H).PosDef := by
    rw [toMatrix_def]
    exact strictPositiveSemidefiniteCone_posDef H
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : B * B = toMatrix H := CFC.sqrt_mul_sqrt_self _ hH.posSemidef.nonneg
  have hu : IsUnit (B * B) := hs.symm ▸ hH.isUnit
  have hp : B.PosDef := hB.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_left hu)
  have hmem : B ∈ 𝕊^n := by
    rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hB.isHermitian
  refine ⟨⟨⟨B,hmem⟩,mem_strictPositiveSemidefiniteCone_of_posDef hp⟩,?_⟩
  rw [toMatrix_def]
  exact hs

theorem small_identity (r : ℝ) (hr : 0 < r) :
    r • (1 : SymmMat) ∈ (𝕊^n₊₊ : Set SymmMat) := by
  apply mem_strictPositiveSemidefiniteCone_of_posDef
  simpa [Algebra.smul_def] using (Matrix.PosDef.one : (1 : Mat).PosDef).smul hr

theorem identity_action (r : ℝ) (x : E) :
    ((r • (1 : SymmMat) : SymmMat) : Mat).toEuclideanLin x = r • x := by
  change (r • (1 : Mat)).toEuclideanLin x = _
  simp

theorem inside_ball (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (v : E)
    (ha : ∀ i, a i ≠ 0) (hv : v ∈ interior (innerLePolyhedron a b)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r * ‖a i‖ < b i - ⟪a i,v⟫ := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  refine ⟨r / 2, by positivity, fun i => ?_⟩
  have hi := norm_pos_iff.mpr (ha i)
  have hx : v + (r / ‖a i‖) • a i ∈ Metric.closedBall v r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hi), div_mul_cancel₀ _ hi.ne']
  have hh := (mem_innerLePolyhedron_iff a b).mp (hsub hx) i
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  rw [show r / ‖a i‖ * ‖a i‖ ^ 2 = r * ‖a i‖ by field_simp] at hh
  nlinarith

set_option maxHeartbeats 550000 in
theorem enclosing_bound {ι : Type*} (a : ι → EuclideanSpace ℝ (Fin n))
    (hull : (interior (convexHull ℝ (Set.range a))).Nonempty) :
    ∃ M : ℝ, ∀ (H : Mat) (v : E), (∀ i, ‖H.toEuclideanLin (a i) - v‖ ≤ 1) → H.det ≤ M := by
  obtain ⟨c,hc⟩ := hull
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨M,hM⟩ := det_bound n (2 / r) (by positivity)
  refine ⟨M,fun H v hf => hM _ ?_⟩
  have hh : convexHull ℝ (Set.range a) ⊆ H.toEuclideanLin ⁻¹' Metric.closedBall v 1 := by
    refine convexHull_min ?_ ((convex_closedBall v 1).linear_preimage H.toEuclideanLin)
    rintro _ ⟨i,rfl⟩
    change H.toEuclideanLin (a i) ∈ Metric.closedBall v 1
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hf i
  intro u hu
  have hc' : dist (H.toEuclideanLin c) v ≤ 1 :=
    Metric.mem_closedBall.mp (hh (hsub (Metric.mem_closedBall_self hr.le)))
  have hu' : c + r • u ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  have hcu : dist (H.toEuclideanLin (c + r • u)) v ≤ 1 := Metric.mem_closedBall.mp (hh (hsub hu'))
  have ht := (dist_triangle_right _ _ v).trans (add_le_add hcu hc')
  rw [dist_eq_norm, map_add, map_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr] at ht
  apply (le_div_iff₀ hr).mpr
  linarith

end EllipsoidBarrier

end
