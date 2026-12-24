/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44

namespace ERealFunction

noncomputable section

/-- The `]-∞,+∞]`-valued scalar penalty `ξ ↦ ω |ξ| - log (1 + ω |ξ|)`. -/
def linearLogAbsPenalty (ω : PosReal) : ℝ → Set.Ioi (⊥ : EReal) :=
  (fun ξ : ℝ ↦ (ω : ℝ) * |ξ| - Real.log (1 + (ω : ℝ) * |ξ|)).toEReal

/-- Coercing `linearLogAbsPenalty ω` back to `EReal` recovers the real-valued formula
`ξ ↦ ω |ξ| - log (1 + ω |ξ|)`. -/
@[simp] theorem linearLogAbsPenalty_apply (ω : PosReal) (ξ : ℝ) :
    (linearLogAbsPenalty ω ξ : EReal) =
      ((ω : ℝ) * |ξ| - Real.log (1 + (ω : ℝ) * |ξ|) : ℝ) := by
  simp [linearLogAbsPenalty, Function.toEReal_apply]

/-- The scalar penalty `linearLogAbsPenalty ω` is even. -/
theorem linearLogAbsPenalty_even (ω : PosReal) :
    Function.Even (linearLogAbsPenalty ω) := by
  intro ξ
  apply Subtype.ext
  simp [linearLogAbsPenalty_apply, abs_neg]

/-- A real function on a convex subset of `ℝ` is convex as soon as it has a supporting line at every
interior point of that subset. -/
theorem convexOn_of_forall_mem_interior_exists_supporting_line {C : Set ℝ} (hC : Convex ℝ C)
    {f : ℝ → ℝ} (h : ∀ z ∈ interior C, ∃ g : ℝ, ∀ y ∈ C, f z + g * (y - z) ≤ f y) :
    _root_.ConvexOn ℝ C f := by
  refine convexOn_iff_forall_pos.2 ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, ← add_smul, hab, one_smul, one_smul]
  -- A strict convex combination of two distinct points is interior.
  have hz : a • x + b • y ∈ interior C := by
    refine interior_maximal ((openSegment_subset_segment ℝ x y).trans (hC.segment_subset hx hy))
      ?_ ⟨a, b, ha, hb, hab, rfl⟩
    rw [openSegment_eq_Ioo' hxy]
    exact isOpen_Ioo
  obtain ⟨g, hg⟩ := h _ hz
  -- Average the supporting line at the two endpoints.
  have hxg := mul_le_mul_of_nonneg_left (hg x hx) ha.le
  have hyg := mul_le_mul_of_nonneg_left (hg y hy) hb.le
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul] at hxg hyg ⊢
  linarith

/-- Helper for Example 24.42: the penalty lies above its tangent line at every point `p`, whose
slope is `ω² p / (1 + ω |p|)`. -/
private theorem linearLogAbs_supporting_line {w : ℝ} (hw : 0 < w) (p y : ℝ) :
    (w * |p| - Real.log (1 + w * |p|)) + w ^ 2 * p / (1 + w * |p|) * (y - p) ≤
      w * |y| - Real.log (1 + w * |y|) := by
  have hu : 0 < 1 + w * |y| := by positivity
  have hv : 0 < 1 + w * |p| := by positivity
  -- Bound the logarithmic increment by `log t ≤ t - 1`.
  have hlog : Real.log (1 + w * |y|) - Real.log (1 + w * |p|) ≤
      (1 + w * |y|) / (1 + w * |p|) - 1 := by
    rw [← Real.log_div hu.ne' hv.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hrew : w * |y| - w * |p| - ((1 + w * |y|) / (1 + w * |p|) - 1) =
      w ^ 2 * (|p| * |y| - |p| ^ 2) / (1 + w * |p|) := by
    field_simp
    ring
  have hslope : w ^ 2 * p / (1 + w * |p|) * (y - p) ≤
      w ^ 2 * (|p| * |y| - |p| ^ 2) / (1 + w * |p|) := by
    rw [div_mul_eq_mul_div, sq_abs]
    refine div_le_div_of_nonneg_right ?_ hv.le
    have hpy : p * y ≤ |p| * |y| := (le_abs_self _).trans (abs_mul p y).le
    have := mul_le_mul_of_nonneg_left hpy (sq_nonneg w)
    linarith
  linarith

/-- The scalar penalty `ξ ↦ ω |ξ| - log (1 + ω |ξ|)` belongs to `Γ₀(ℝ)`. -/
theorem linearLogAbsPenalty_mem_gammaZero (ω : PosReal) :
    linearLogAbsPenalty ω ∈ Γ₀(ℝ) := by
  have hω : 0 < (ω : ℝ) := ω.2
  refine real_toEReal_mem_gammaZero_of_continuous_convexOn_univ _ ?_ ?_
  · have hcont : Continuous fun ξ : ℝ ↦ 1 + (ω : ℝ) * |ξ| := by fun_prop
    exact (continuous_const.mul continuous_abs).sub
      (hcont.log fun ξ ↦ (by positivity : (0 : ℝ) < 1 + (ω : ℝ) * |ξ|).ne')
  · exact convexOn_of_forall_mem_interior_exists_supporting_line convex_univ
      fun z _ ↦ ⟨_, fun y _ ↦ linearLogAbs_supporting_line hω z y⟩

/-- Helper for Example 24.42: the displayed root `t` is nonnegative and solves the scalar optimality
equation `m - t = ω² t / (1 + ω t)`, for `m = |ξ|`. -/
private theorem linearLogAbs_root {w m : ℝ} (hw : 0 < w) (hm : 0 ≤ m) :
    let t := (w * m - w ^ (2 : ℕ) - 1 +
      Real.sqrt (|w * m - w ^ (2 : ℕ) - 1| ^ (2 : ℕ) + 4 * w * m)) / (2 * w)
    0 ≤ t ∧ m - t = w ^ 2 * t / (1 + w * t) := by
  intro t
  have hrad : 0 ≤ |w * m - w ^ (2 : ℕ) - 1| ^ (2 : ℕ) + 4 * w * m := by positivity
  have hsq := Real.sq_sqrt hrad
  have hle : |w * m - w ^ (2 : ℕ) - 1| ≤
      Real.sqrt (|w * m - w ^ (2 : ℕ) - 1| ^ (2 : ℕ) + 4 * w * m) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hw.le hm])
  have ht0 : 0 ≤ t :=
    div_nonneg (by linarith [neg_abs_le (w * m - w ^ (2 : ℕ) - 1)]) (by positivity)
  refine ⟨ht0, ?_⟩
  have ht : 2 * w * t = w * m - w ^ (2 : ℕ) - 1 +
      Real.sqrt (|w * m - w ^ (2 : ℕ) - 1| ^ (2 : ℕ) + 4 * w * m) := by
    simp only [t]
    field_simp
  have hden : 0 < 1 + w * t := by positivity
  rw [eq_div_iff hden.ne']
  -- `t` is a root of `w t² - (w m - w² - 1) t - m = 0`.
  have hroot : (2 * w * t - (w * m - w ^ 2 - 1)) ^ 2 = (w * m - w ^ 2 - 1) ^ 2 + 4 * w * m := by
    rw [ht, ← sq_abs (w * m - w ^ 2 - 1)]
    linarith
  have h4 : 4 * w * ((m - t) * (1 + w * t) - w ^ 2 * t) = 0 := by linarith
  have := (mul_eq_zero.1 h4).resolve_left (by positivity)
  linarith

/-- Example 24.42: for `ω ∈ ℝ_{++}` and
`φ(ξ) = ω |ξ| - log (1 + ω |ξ|)`, the proximity operator of `φ` is the displayed
signed quadratic-root formula `(24.79)`. -/
theorem prox_linearLogAbsPenalty_eq_sign_mul_quadratic_root (ω : PosReal) :
    Prox[linearLogAbsPenalty ω, linearLogAbsPenalty_mem_gammaZero ω] =
      fun ξ : ℝ ↦
        Real.sign ξ *
          (((ω : ℝ) * |ξ| - (ω : ℝ) ^ (2 : ℕ) - 1 +
                Real.sqrt
                  (|((ω : ℝ) * |ξ| - (ω : ℝ) ^ (2 : ℕ) - 1)| ^ (2 : ℕ) +
                    4 * (ω : ℝ) * |ξ|)) /
            (2 * (ω : ℝ))) := by
  have hω : 0 < (ω : ℝ) := ω.2
  funext ξ
  obtain ⟨ht0, hroot⟩ := linearLogAbs_root hω (abs_nonneg ξ)
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (linearLogAbsPenalty_mem_gammaZero ω) ξ _).2 ?_
  generalize ((ω : ℝ) * |ξ| - (ω : ℝ) ^ (2 : ℕ) - 1 + Real.sqrt
    (|((ω : ℝ) * |ξ| - (ω : ℝ) ^ (2 : ℕ) - 1)| ^ (2 : ℕ) + 4 * (ω : ℝ) * |ξ|)) /
      (2 * (ω : ℝ)) = t at ht0 hroot ⊢
  -- The optimality equation identifies `ξ - p` with the slope of the penalty at `p`.
  have hslope : ξ - Real.sign ξ * t =
      (ω : ℝ) ^ 2 * (Real.sign ξ * t) / (1 + (ω : ℝ) * |Real.sign ξ * t|) := by
    rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
    · rw [abs_of_neg hξ] at hroot
      rw [Real.sign_of_neg hξ, neg_one_mul, abs_neg, abs_of_nonneg ht0, mul_neg, neg_div, ← hroot]
      ring
    · simp
    · rw [abs_of_pos hξ] at hroot
      rw [Real.sign_of_pos hξ, one_mul, abs_of_nonneg ht0, hroot]
  rw [mem_subdifferential_iff]
  intro y
  have hline := linearLogAbs_supporting_line hω (Real.sign ξ * t) y
  rw [← hslope] at hline
  change ((inner ℝ (y - Real.sign ξ * t) (ξ - Real.sign ξ * t) : ℝ) : EReal) +
    (linearLogAbsPenalty ω (Real.sign ξ * t) : EReal) ≤ (linearLogAbsPenalty ω y : EReal)
  rw [linearLogAbsPenalty_apply, linearLogAbsPenalty_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
    RCLike.inner_apply, conj_trivial]
  linarith

end

end ERealFunction
