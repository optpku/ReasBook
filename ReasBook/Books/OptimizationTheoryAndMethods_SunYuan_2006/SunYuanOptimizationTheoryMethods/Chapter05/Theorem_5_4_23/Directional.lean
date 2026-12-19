/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Scaling

/-!
# Directional consistency and superlinear rates for restricted Broyden steps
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

theorem normalized_error (hB : A.B0.PosDef) (hy : BoundedSecants A) (hs : Search A) :
    Tendsto (fun k => ‖(act (A.B k) - act (G h)) (s A k)‖ / ‖s A k‖) atTop (𝓝 0) := by
  obtain ⟨T,hT,ht⟩ := exists_scaling h
  obtain ⟨V₀,hv⟩ := estimates h A hT hB hy
  obtain ⟨K,hK,hu⟩ := scaled_error h A T hy hs
  let e := fun k => b A k - (G h).toEuclideanLin (s A k)
  have hlim : Tendsto (fun k => ‖T.toEuclideanLin (e k)‖ ^ 2 / d A k) atTop (𝓝 0) := by
    simp only [e, map_sub]
    exact hv.local_convergence (S := fun k => T.toEuclideanLin ((G h).toEuclideanLin (s A k)))
      (fun k => ht _ _) (fun k => ht _ _) (gap_nonneg h A) (gap_mono h A hs)
      (decreases h A hT hB hs) hK hu
  obtain ⟨L,hL,hb⟩ := hy
  have hbound : Tendsto (fun k =>
      Real.sqrt (‖T⁻¹‖ ^ 2 * L * (‖T.toEuclideanLin (e k)‖ ^ 2 / d A k))) atTop (𝓝 0) := by
    simpa using (hlim.const_mul (‖T⁻¹‖ ^ 2 * L)).sqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k => ?_)
  have hd : d A k ≤ L * ‖s A k‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg (s A k))).trans_eq (by ring)
  have hsn := norm_pos_iff.mpr (sn A k)
  have hd' := dp A k
  change ‖e k‖ / ‖s A k‖ ≤ _
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hsn) hd']
  have hn := pow_le_pow_left₀ (norm_nonneg _) (action_norm_reverse hT (e k)) 2
  exact (mul_le_mul hn hd hd'.le (sq_nonneg _)).trans_eq (by ring)

theorem direction_error (hB : A.B0.PosDef) (hy : BoundedSecants A) (hs : Search A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ‖gradient f (A.x k) + act (G h) (A.d k)‖ ≤ ε * ‖A.d k‖ := by
  intro ε he
  filter_upwards [(normalized_error h A hB hy hs).eventually (gt_mem_nhds he)] with k hk
  have hstep := (div_lt_iff₀ (norm_pos_iff.mpr (sn A k))).mp hk
  rw [step_eq, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (A.stepSize_pos k)]
    at hstep
  have hh : (act (A.B k) - act (G h)) (A.d k) =
      -(gradient f (A.x k) + act (G h) (A.d k)) := by
    rw [ContinuousLinearMap.sub_apply, grad_eq, neg_add]
    change (A.B k).toEuclideanLin (A.d k) - _ = _
    rw [slope A hB, sub_eq_add_neg]
  rw [hh, norm_neg, mul_left_comm ε] at hstep
  exact (lt_of_mul_lt_mul_left hstep (A.stepSize_pos k).le).le

theorem secant_eq (hB : A.B0.PosDef) (k) :
    act (A.B k) (A.x (k+1) - A.x k) = -A.α k • gradient f (A.x k) := by
  rw [grad_eq]
  exact action_step A hB k

theorem never_optimal (hB : A.B0.PosDef) (k) : ‖A.x k - h.xStar‖ ≠ 0 := by
  intro he
  have hzero : A.g k = 0 := by
    rw [← grad_eq A k, sub_eq_zero.mp (norm_eq_zero.mp he), grad_zero]
  have hh := bp A k
  simp [p, action_step A hB, hzero] at hh

theorem rate (hB : A.B0.PosDef) (hy : BoundedSecants A) (hs : Search A)
    (hα : Tendsto A.α atTop (𝓝 1)) : HasSuperlinearConvergenceTo A.x h.xStar := by
  have ht := iterates_converge h A hB hy hs
  have hr := QuasiNewton.tendsto_error_ratio_of_scaled_secant
    (B := fun k => act (A.B k)) (α := A.α)
    (grad_strict h).hasFDerivAt (grad_zero h) ht h.m_pos
    (QuasiNewton.lower_bound_of_quadratic (quadratic h))
    (.of_forall (secant_eq A hB)) (normalized_error h A hB hy hs) hα
  exact ⟨ht,Asymptotics.isLittleO_of_tendsto
    (fun k hk => (never_optimal h A hB k hk).elim) hr⟩

end RestrictedBroydenAnalysis

end
