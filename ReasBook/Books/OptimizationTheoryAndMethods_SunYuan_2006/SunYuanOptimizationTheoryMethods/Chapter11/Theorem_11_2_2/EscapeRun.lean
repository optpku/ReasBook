/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.EscapeLift

/-! # A full run of Algorithm 11.2.1 with a linear equality -/

noncomputable section

open Filter Real

namespace VariableEliminationMethod.Escape

lemma m_sq (k : ℕ) : m (X k) ^ 2 ≤ 1 := by
  have hu : m (X k) ≤ 1 := by linarith [(m_bounds (X_ge k)).2, a_le (X_ge k)]
  simpa using pow_le_pow_left₀ (m_pos (X_ge k)).le hu 2

lemma g_norm (k : ℕ) : 2 ≤ ‖g k‖ ∧ ‖g k‖ ≤ 3 := by
  have he : ‖g k‖ ^ 2 = 4 * m (X k)^2 + 4 := by
    rw [← real_inner_self_eq_norm_sq, dot, g, v_zero, v_one]
    linear_combination 4 * sign_sq k
  constructor <;> nlinarith [norm_nonneg (g k), m_sq k, sq_nonneg (m (X k))]

lemma d_norm (k : ℕ) : 1 ≤ ‖d k‖ ∧ ‖d k‖ ≤ 2 := by
  have he : ‖d k‖ ^ 2 = 1 + m (X (k+1)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, dot, d, v_zero, v_one, ← sq (-signAt k * _),
      mul_pow, neg_sq, sign_sq, one_mul, one_mul]
  constructor <;> nlinarith [norm_nonneg (d k), m_sq (k+1), sq_nonneg (m (X (k+1)))]

lemma dot_bound (k : ℕ) : a (X k) / 2 ≤ -inner ℝ (d k) (g k) := by
  have he : -inner ℝ (d k) (g k) = 2 * (m (X k) + m (X (k+1))) := by
    rw [dot, d, g, v_zero, v_zero, v_one, v_one]
    linear_combination (2 * m (X (k+1))) * sign_sq k
  linarith [(m_bounds (X_ge k)).1, m_pos (X_ge (k+1))]

lemma angle (k : ℕ) :
    (X (k+1) - X k) / 1440 ≤ (-inner ℝ (d k) (g k) / (‖d k‖ * ‖g k‖)) ^ 2 := by
  have hl : 0 < ‖d k‖ * ‖g k‖ :=
    mul_pos (by linarith [(d_norm k).1]) (by linarith [(g_norm k).1])
  have hu : ‖d k‖ * ‖g k‖ ≤ 2 * 3 :=
    mul_le_mul (d_norm k).2 (g_norm k).2 (norm_nonneg _) (by norm_num)
  have he : a (X k) / 12 ≤ -inner ℝ (d k) (g k) / (‖d k‖ * ‖g k‖) := by
    rw [le_div_iff₀ hl]
    linarith [dot_bound k, mul_le_mul_of_nonneg_left hu (a_pos (X k)).le]
  refine le_trans ?_ (pow_le_pow_left₀ (by linarith [a_pos (X k)]) he 2)
  rw [X]
  linarith [((step_spec k).bounds (X_ge k)).2]

def search : Search where
  f := F
  x := p
  dir := d
  t k := step (X k)
  grad := g
  actual := grad
  descent k := by
    rw [real_inner_comm]
    linarith [dot_bound k, a_pos (X k)]
  pos := step_pos
  next := update
  exact_min k t h := exact_ray k t h.le

def run : @VariableEliminationMethod 1 2 := search.run

lemma inverse_bounded : run.uniformlyBoundedConstraintGramInverse := search.inverse_bounded

lemma residual (k : ℕ) : run.sourceStationarityResidualAt k = (0, g k) :=
  search.residual k

lemma lower : 2 ≤ liminf (fun k => ‖run.sourceStationarityResidualAt k‖) atTop := by
  have h : IsBoundedUnder (· ≤ ·) atTop (fun k => ‖run.sourceStationarityResidualAt k‖) :=
    ⟨3, eventually_map.mpr (Eventually.of_forall fun k => by simp [residual, (g_norm k).2])⟩
  apply le_liminf_of_le h.isCoboundedUnder_ge
  exact Eventually.of_forall fun k => by simp [residual, (g_norm k).1]

end VariableEliminationMethod.Escape
