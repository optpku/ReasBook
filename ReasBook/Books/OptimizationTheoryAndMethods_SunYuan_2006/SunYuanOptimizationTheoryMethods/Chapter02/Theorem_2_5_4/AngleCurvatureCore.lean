/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Helper for Chapter02 Theorem 2.5.4: the angle condition bounds the directional derivative
away from `0` once the gradient norm has a positive lower bound. -/
lemma le_neg_inner_div_norm_of_angle_le
    {u v : E} {μ ε : ℝ}
    (hε : ε ≤ ‖u‖)
    (hv : v ≠ 0)
    (hμ : 0 < μ)
    (hangle : InnerProductGeometry.angle v (-u) ≤ Real.pi / 2 - μ) :
    ε * Real.sin μ ≤ -(inner ℝ u v / ‖v‖) := by
  have hangle_nonneg : 0 ≤ InnerProductGeometry.angle v (-u) :=
    InnerProductGeometry.angle_nonneg _ _
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hcos_lower :
      Real.sin μ ≤ Real.cos (InnerProductGeometry.angle v (-u)) := by
    have hcos :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        hangle_nonneg
        (by linarith [Real.pi_pos])
        hangle
    simpa [Real.cos_pi_div_two_sub] using hcos
  have hmul_cos_lower :
      ‖u‖ * Real.sin μ ≤ ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) :=
    mul_le_mul_of_nonneg_left hcos_lower (norm_nonneg _)
  calc
    ε * Real.sin μ ≤ ‖u‖ * Real.sin μ := by
      exact mul_le_mul_of_nonneg_right hε (le_of_lt hsin_pos)
    _ ≤ ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) := hmul_cos_lower
    _ = -(inner ℝ u v / ‖v‖) := by
      have hv_norm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hrewrite :
          ‖u‖ * Real.cos (InnerProductGeometry.angle v (-u)) = (-inner ℝ u v) / ‖v‖ := by
        apply (eq_div_iff hv_norm_ne).2
        calc
          (‖u‖ * Real.cos (InnerProductGeometry.angle v (-u))) * ‖v‖
              = Real.cos (InnerProductGeometry.angle v (-u)) * (‖v‖ * ‖u‖) := by ring
          _ = inner ℝ v (-u) := by
            simpa using (InnerProductGeometry.cos_angle_mul_norm_mul_norm v (-u))
          _ = -inner ℝ u v := by simp [real_inner_comm]
      simpa [neg_div] using hrewrite

/-- Helper for Chapter02 Theorem 2.5.4: the Wolfe curvature inequality controls the
gradient-difference norm from below by the normalized directional derivative gap. -/
lemma wolfePowellCurvature_difference_norm_lower_bound
    {u v s : E} {σ : ℝ}
    (hcurv : σ * inner ℝ u s ≤ inner ℝ v s)
    (hdesc : inner ℝ u s < 0) :
    (1 - σ) * (-(inner ℝ u s / ‖s‖)) ≤ ‖v - u‖ := by
  have hs_pos : 0 < ‖s‖ := by
    refine norm_pos_iff.2 ?_
    intro hs_zero
    exact (lt_irrefl (0 : ℝ)) <| by simpa [hs_zero] using hdesc
  let a : ℝ := inner ℝ u s
  let b : ℝ := inner ℝ v s
  let diff : E := v - u
  have hgap' :
      (1 - σ) * (-a) ≤ b - a := by
    refine (le_sub_iff_add_le).2 ?_
    calc
      (1 - σ) * (-a) + a = σ * a := by
        dsimp [a]
        ring
      _ ≤ b := hcurv
  have hgap :
      (1 - σ) * (-a) ≤ inner ℝ diff s := by
    simpa [diff, a, b, inner_sub_left] using hgap'
  have hnorm_bound :
      (1 - σ) * (-a) ≤ ‖diff‖ * ‖s‖ :=
    le_trans hgap (real_inner_le_norm diff s)
  calc
    (1 - σ) * (-(inner ℝ u s / ‖s‖)) = (1 - σ) * ((-a) / ‖s‖) := by
      rw [show inner ℝ u s = a by rfl, neg_div]
    _ = ((1 - σ) * (-a)) / ‖s‖ := by rw [mul_div_assoc]
    _ ≤ (‖diff‖ * ‖s‖) / ‖s‖ := by
      exact div_le_div_of_nonneg_right hnorm_bound (le_of_lt hs_pos)
    _ = ‖diff‖ := by rw [mul_div_assoc, div_self hs_pos.ne', mul_one]
    _ = ‖v - u‖ := by rfl

end Theorem254
