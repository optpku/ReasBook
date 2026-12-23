/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Potential
import ReasLib.Optimization.QuasiNewton.BroydenCriterion

/-!
# Step bounds shared by Wolfe and exact line search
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

def s (k : ℕ) := A.x (k+1) - A.x k
def y (k : ℕ) := A.g (k+1) - A.g k
def b (k : ℕ) := (A.B k).toEuclideanLin (s A k)
def p (k : ℕ) := ⟪s A k, b A k⟫
def d (k : ℕ) := ⟪s A k, y A k⟫
def gap (k : ℕ) := f (A.x k) - f h.xStar

/-- It suffices to bound the gradient differences on the actual chords. -/
def BoundedSecants : Prop := ∃ L : ℝ, 0 < L ∧ ∀ k, ‖y A k‖ ≤ L * ‖s A k‖

/-- Progress measured using the realized secant curvature. -/
def Search : Prop := ∃ c : ℝ, 0 < c ∧ ∀ k, c * ⟪s A k, A.g k⟫ ^ 2 ≤
    (f (A.x k) - f (A.x (k+1))) * d A k

theorem grad_eq (k : ℕ) : gradient f (A.x k) = A.g k := (A.hasGradientAt k).gradient

theorem bp (k : ℕ) : 0 < p A k := by
  unfold p b
  rw [← dot_inner]
  exact A.step_quadratic_pos k

theorem dp (k : ℕ) : 0 < d A k := by
  unfold d
  rw [← dot_inner]
  exact A.secant_curvature_pos k

theorem sn (k : ℕ) : s A k ≠ 0 := by
  intro hs
  have h := dp A k
  simp [d, hs] at h

theorem matrices (hB : A.B0.PosDef) : ∀ k : ℕ, (A.B k).PosDef := by
  intro k
  induction k with
  | zero => rwa [A.B_zero]
  | succ k hk =>
    rw [A.broyden_update]
    exact restricted_broyden_hessian_update_posDef_of_posDef _ _ _ _ hk A.theta_mem
      (A.secant_curvature_pos k) (A.step_quadratic_pos k)

theorem mul_apply (C B : M) (x : V) :
    (C * B).toEuclideanLin x = C.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective
  simp [Matrix.mulVec_mulVec]

theorem slope (hB : A.B0.PosDef) (k : ℕ) :
    (A.B k).toEuclideanLin (A.d k) = -A.g k := by
  rw [A.direction_eq, map_neg, ← mul_apply, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (matrices A hB k).isUnit)]
  simp

theorem step_eq (k : ℕ) : s A k = A.α k • A.d k := by
  unfold s
  rw [A.update, add_sub_cancel_left]

theorem action_step (hB : A.B0.PosDef) (k : ℕ) : b A k = -A.α k • A.g k := by
  rw [b, step_eq, map_smul, slope A hB, smul_neg, neg_smul]

theorem gap_nonneg (k : ℕ) : 0 ≤ gap h A k :=
  restrictedBroyden_suboptimality_nonneg_onDomain f D h (A.x k) (A.iterates_mem k)

theorem secant_lower (k : ℕ) : h.m * ‖s A k‖ ^ 2 ≤ d A k := by
  have hl := restrictedBroyden_gradientStrongMonotoneAlongChordOnDomain f D h
    (A.iterates_mem k) (A.iterates_mem (k+1))
  rw [grad_eq, grad_eq] at hl
  unfold d
  rw [real_inner_comm, ← dot_inner]
  exact hl

theorem gap_upper (k : ℕ) : gap h A k ≤ (1 / h.m) * ‖A.g k‖ ^ 2 := by
  have hu := restrictedBroyden_suboptimality_le_invMulGradientSq_onDomainLocal f D h
    (A.x k) (A.iterates_mem k)
  rwa [grad_eq] at hu

theorem objective_mono (hs : Search A) (k : ℕ) : f (A.x (k+1)) ≤ f (A.x k) := by
  obtain ⟨c,hc,hs⟩ := hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((mul_nonneg hc.le (sq_nonneg _)).trans (hs k)) (dp A k))

theorem gap_mono (hs : Search A) (k : ℕ) : gap h A (k+1) ≤ gap h A k :=
  sub_le_sub (objective_mono A hs k) le_rfl

abbrev act (T : M) : V →L[ℝ] V := (Matrix.toEuclideanCLM : M ≃⋆ₐ[ℝ] V →L[ℝ] V) T

theorem action_norm (T : M) (x : V) : ‖T.toEuclideanLin x‖ ≤ ‖T‖ * ‖x‖ := by
  exact (act T).le_opNorm x

theorem action_norm_reverse {T : M} (hT : IsUnit T) (x : V) :
    ‖x‖ ≤ ‖T⁻¹‖ * ‖T.toEuclideanLin x‖ := by
  have hh := action_norm T⁻¹ (T.toEuclideanLin x)
  rw [← mul_apply, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hT)] at hh
  simpa using hh

theorem slope_sq {T : M} (hT : IsUnit T) (hB : A.B0.PosDef) (k : ℕ) {K : ℝ}
    (hk : ‖T.toEuclideanLin (b A k)‖ ^ 2 / p A k ≤ K * (p A k / d A k)) :
    ‖A.g k‖ ^ 2 * d A k ≤ ‖T⁻¹‖ ^ 2 * K * ⟪s A k, A.g k⟫ ^ 2 := by
  have he : ‖T.toEuclideanLin (b A k)‖ ^ 2 * d A k ≤ K * p A k ^ 2 := by
    have hp := bp A k
    have hd := dp A k
    field_simp at hk
    linarith only [hk]
  have hh : ‖b A k‖ ^ 2 * d A k ≤ ‖T⁻¹‖ ^ 2 * (K * p A k ^ 2) := by
    have hv := pow_le_pow_left₀ (norm_nonneg _) (action_norm_reverse hT (b A k)) 2
    rw [mul_pow] at hv
    exact (mul_le_mul_of_nonneg_right hv (dp A k).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [p, action_step A hB, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (A.stepSize_pos k)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (A.stepSize_pos k))
  linarith only [hh]

theorem decreases {T : M} (hT : IsUnit T) (hB : A.B0.PosDef) (hs : Search A) :
    Decreases (p A) (d A) (fun k => T.toEuclideanLin (b A k)) (gap h A) := by
  obtain ⟨c,hc,hstep⟩ := hs
  intro K hK
  have hm := h.m_pos
  refine ⟨(1 / h.m) * (‖T⁻¹‖ ^ 2 * K) / c, by positivity, fun k hk => ?_⟩
  have he := slope_sq A hT hB k hk
  have hd : ⟪s A k,A.g k⟫ ^ 2 ≤ (gap h A k - gap h A (k+1)) * d A k / c := by
    rw [le_div_iff₀ hc, gap, gap]
    linarith only [hstep k]
  apply le_of_mul_le_mul_right _ (dp A k)
  calc
    _ ≤ (1 / h.m) * ‖A.g k‖ ^ 2 * d A k :=
      mul_le_mul_of_nonneg_right (gap_upper h A k) (dp A k).le
    _ = 1 / h.m * (‖A.g k‖ ^ 2 * d A k) := mul_assoc _ _ _
    _ ≤ 1 / h.m * (‖T⁻¹‖ ^ 2 * K *
          ((gap h A k - gap h A (k+1)) * d A k / c)) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
        (by positivity)
    _ = _ := by ring

include h in
theorem estimates {T : M} (hT : IsUnit T) (hB : A.B0.PosDef) (hy : BoundedSecants A) :
    ∃ C, Estimates A.θ C (fun k => potential T (A.B k)) (p A) (d A)
        (fun k => T.toEuclideanLin (b A k)) (fun k => T.toEuclideanLin (y A k)) := by
  obtain ⟨L,hL,hb⟩ := hy
  have hm := h.m_pos
  refine ⟨(‖T‖ * L) ^ 2 / h.m + 1, ⟨A.theta_mem.1.le,A.theta_mem.2⟩,
    by positivity,bp A,dp A,?_,fun k => potential_nonneg hT (matrices A hB k),?_⟩
  · intro k
    apply le_add_of_le_of_nonneg _ zero_le_one
    rw [div_le_div_iff₀ (dp A k) h.m_pos]
    have ht : ‖T.toEuclideanLin (y A k)‖ ≤ ‖T‖ * L * ‖s A k‖ :=
      (action_norm _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _))
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
    rw [mul_pow] at hh
    exact (mul_le_mul_of_nonneg_right hh hm.le).trans
      (by rw [mul_assoc, mul_comm (‖s A k‖ ^ 2)]; exact mul_le_mul_of_nonneg_left (secant_lower h A k) (sq_nonneg _))
  · intro k
    rw [A.broyden_update]
    exact change_bound hT (matrices A hB k) (s A k) (y A k) (dp A k) (bp A k) A.theta_mem.1.le

theorem gap_zero (hB : A.B0.PosDef) (hy : BoundedSecants A) (hs : Search A) :
    Tendsto (gap h A) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := estimates h A (T := 1) isUnit_one hB hy
  exact hC.global_convergence (gap_nonneg h A) (gap_mono h A hs)
    (decreases h A isUnit_one hB hs)

theorem iterates_converge (hB : A.B0.PosDef) (hy : BoundedSecants A) (hs : Search A) :
    Tendsto A.x atTop (𝓝 h.xStar) := by
  obtain ⟨c,hc,hx⟩ := exists_pos_mul_distSq_le_suboptimality_onDomain f D h
  have ht := ((gap_zero h A hB hy hs).div_const c).sqrt
  rw [zero_div, Real.sqrt_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun k => norm_nonneg _) (fun k => ?_)
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr
    ((mul_comm _ _).trans_le (hx (A.x k) (A.iterates_mem k))))

end RestrictedBroydenAnalysis

end
