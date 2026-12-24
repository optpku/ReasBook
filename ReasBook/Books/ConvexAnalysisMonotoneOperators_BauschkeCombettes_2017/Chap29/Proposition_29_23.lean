/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Example_29_20

open scoped InnerProductSpace

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {u₁ u₂ x : H} {η₁ η₂ : ℝ}

local notation "C" =>
  innerProductClosedSublevelSet u₁ η₁ ∩ innerProductClosedSublevelSet u₂ η₂

local notation "gramDet" =>
  ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - |⟪u₁, u₂⟫_ℝ| ^ 2

local notation "Case1" =>
  ⟪x, u₁⟫_ℝ ≤ η₁ ∧ ⟪x, u₂⟫_ℝ ≤ η₂

local notation "Case2" =>
  ‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) >
      ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂) ∧
    ‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) >
      ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)

local notation "Case3" =>
  ⟪x, u₂⟫_ℝ > η₂ ∧
    ‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) ≤
      ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂)

local notation "Case4" =>
  ⟪x, u₁⟫_ℝ > η₁ ∧
    ‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) ≤
      ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)

local notation "nu1Case2" =>
  (‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) -
      ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂)) / gramDet

local notation "nu2Case2" =>
  (‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) -
      ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)) / gramDet

local notation "nu2Case3" =>
  (⟪x, u₂⟫_ℝ - η₂) / ‖u₂‖ ^ 2

local notation "nu1Case4" =>
  (⟪x, u₁⟫_ℝ - η₁) / ‖u₁‖ ^ 2

/-- Helper for Proposition 29.23: closed half-spaces are closed. -/
private lemma isClosed_innerProductClosedSublevelSet (u : H) (η : ℝ) :
    IsClosed (innerProductClosedSublevelSet u η) :=
  isClosed_Iic.preimage (innerSLFlip ℝ u).continuous

/-- Helper for Proposition 29.23: closed half-spaces are convex. -/
private lemma convex_innerProductClosedSublevelSet (u : H) (η : ℝ) :
    Convex ℝ (innerProductClosedSublevelSet u η) :=
  (convex_Iic η).linear_preimage (innerSLFlip ℝ u).toLinearMap

/-- Helper for Proposition 29.23: a positive Gram determinant forces both vectors to be nonzero. -/
private lemma norm_sq_pos_of_gram_det_pos (hdet : 0 < gramDet) :
    0 < ‖u₁‖ ^ 2 ∧ 0 < ‖u₂‖ ^ 2 := by
  have h : 0 < ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := by
    nlinarith [sq_nonneg |⟪u₁, u₂⟫_ℝ|]
  exact (pos_and_pos_or_neg_and_neg_of_mul_pos h).resolve_right fun h' ↦
    absurd h'.1 (not_lt.2 (sq_nonneg _))

/-- Helper for Proposition 29.23: Cramer's rule for the Gram system of `u₁` and `u₂`. -/
private lemma gram_solution (hdet : 0 < gramDet) (a b : ℝ) :
    (‖u₂‖ ^ 2 * a - ⟪u₁, u₂⟫_ℝ * b) / gramDet * ‖u₁‖ ^ 2 +
        (‖u₁‖ ^ 2 * b - ⟪u₁, u₂⟫_ℝ * a) / gramDet * ⟪u₁, u₂⟫_ℝ = a ∧
      (‖u₂‖ ^ 2 * a - ⟪u₁, u₂⟫_ℝ * b) / gramDet * ⟪u₁, u₂⟫_ℝ +
        (‖u₁‖ ^ 2 * b - ⟪u₁, u₂⟫_ℝ * a) / gramDet * ‖u₂‖ ^ 2 = b := by
  have hne : gramDet ≠ 0 := hdet.ne'
  rw [sq_abs] at hne ⊢
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
    ring

/-- Helper for Proposition 29.23: inner products of `x - ν₁ • u₁ - ν₂ • u₂` with `u₁` and `u₂`. -/
private lemma inner_sub_smul_sub_smul (ν₁ ν₂ : ℝ) :
    ⟪x - ν₁ • u₁ - ν₂ • u₂, u₁⟫_ℝ =
        ⟪x, u₁⟫_ℝ - (ν₁ * ‖u₁‖ ^ 2 + ν₂ * ⟪u₁, u₂⟫_ℝ) ∧
      ⟪x - ν₁ • u₁ - ν₂ • u₂, u₂⟫_ℝ =
        ⟪x, u₂⟫_ℝ - (ν₁ * ⟪u₁, u₂⟫_ℝ + ν₂ * ‖u₂‖ ^ 2) := by
  constructor
  · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂]
    ring
  · rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring

/-- Helper for Proposition 29.23: the optimality conditions with multipliers `ν₁` and `ν₂` identify
the projection onto the intersection of the two half-spaces. -/
private lemma projectionPoint_eq_sub_smul_sub_smul (hC : IsChebyshev C) {ν₁ ν₂ : ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (hp₁ : ⟪x - ν₁ • u₁ - ν₂ • u₂, u₁⟫_ℝ ≤ η₁) (hp₂ : ⟪x - ν₁ • u₁ - ν₂ • u₂, u₂⟫_ℝ ≤ η₂)
    (hc₁ : ν₁ * ⟪x - ν₁ • u₁ - ν₂ • u₂, u₁⟫_ℝ = ν₁ * η₁)
    (hc₂ : ν₂ * ⟪x - ν₁ • u₁ - ν₂ • u₂, u₂⟫_ℝ = ν₂ * η₂) :
    P[C, hC] x = x - ν₁ • u₁ - ν₂ • u₂ := by
  refine ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hC
    ((convex_innerProductClosedSublevelSet u₁ η₁).inter
      (convex_innerProductClosedSublevelSet u₂ η₂))).2
        ⟨⟨mem_innerProductClosedSublevelSet_iff.2 hp₁,
          mem_innerProductClosedSublevelSet_iff.2 hp₂⟩, fun y hy ↦ ?_⟩).symm
  have hy₁ := mul_le_mul_of_nonneg_left (mem_innerProductClosedSublevelSet_iff.1 hy.1) hν₁
  have hy₂ := mul_le_mul_of_nonneg_left (mem_innerProductClosedSublevelSet_iff.1 hy.2) hν₂
  have hres : x - (x - ν₁ • u₁ - ν₂ • u₂) = ν₁ • u₁ + ν₂ • u₂ := by abel
  rw [hres, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_left y _ u₁, inner_sub_left y _ u₂]
  linarith

/-- Helper for Proposition 29.23: the propositional part of the case partition. -/
private lemma xor_of_excluded {p q r s : Prop} (h₁ : ¬(p ∧ q ∧ ¬r ∧ ¬s))
    (h₂ : ¬(¬p ∧ ¬q ∧ r ∧ s)) (h₃ : ¬(p ∧ ¬q ∧ ¬r ∧ s)) (h₄ : ¬(q ∧ ¬p ∧ ¬s ∧ r)) :
    Xor (p ∧ q) (Xor (¬r ∧ ¬s) (Xor (¬q ∧ r) (¬p ∧ s))) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp_all [Xor]

/-- Helper for Proposition 29.23: exactly one of the four sign patterns occurs. -/
private lemma xor_sign_patterns {A B g a b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hdet : 0 < A * B - g ^ 2) :
    Xor (a ≤ 0 ∧ b ≤ 0) (Xor (B * a > g * b ∧ A * b > g * a)
      (Xor (b > 0 ∧ B * a ≤ g * b) (a > 0 ∧ A * b ≤ g * a))) := by
  -- Four combinations of signs contradict the positivity of the determinant.
  have h1 : ¬(a ≤ 0 ∧ b ≤ 0 ∧ g * b < B * a ∧ g * a < A * b) := by
    rintro ⟨ha, hb, hP, hQ⟩
    have h := mul_lt_mul'' (neg_lt_neg hP) (neg_lt_neg hQ)
      (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hB.le ha))
      (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hA.le hb))
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hb]
  have h2 : ∀ {A B a b : ℝ}, 0 < A → 0 < B → 0 < A * B - g ^ 2 →
      ¬(a ≤ 0 ∧ 0 < b ∧ g * b < B * a ∧ A * b ≤ g * a) := by
    rintro A B a b hA hB hdet ⟨ha, hb, hP, hQ⟩
    have hBa : B * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB.le ha
    have h := mul_lt_mul (neg_lt_neg hP) hQ (mul_pos hA hb) (neg_nonneg.2 (hP.le.trans hBa))
    nlinarith [mul_nonneg (neg_nonneg.2 ha) hb.le]
  have h3 : ¬(0 < a ∧ 0 < b ∧ B * a ≤ g * b ∧ A * b ≤ g * a) := by
    rintro ⟨ha, hb, hP, hQ⟩
    have h := mul_le_mul hP hQ (mul_pos hA hb).le ((mul_pos hB ha).le.trans hP)
    nlinarith [mul_pos ha hb]
  have h4 := @h2 A B a b hA hB hdet
  have h5 := @h2 B A b a hB hA (by rwa [mul_comm B A])
  simp only [gt_iff_lt, ← not_le] at h1 h3 h4 h5 ⊢
  exact xor_of_excluded h1 h3 h4 h5

/-- Proposition 29.23 (1): if
`‖u₁‖^2 ‖u₂‖^2 > |⟪u₁, u₂⟫_ℝ|^2`, then
`C = {y | ⟪y, u₁⟫_ℝ ≤ η₁} ∩ {y | ⟪y, u₂⟫_ℝ ≤ η₂}` is nonempty. -/
theorem innerProductClosedSublevelSetInter_nonempty_of_gram_det_pos
    (hdet : 0 < gramDet) :
    Set.Nonempty C := by
  -- Solve the Gram system for a point on both bounding hyperplanes.
  obtain ⟨h₁, h₂⟩ := gram_solution hdet (-η₁) (-η₂)
  obtain ⟨hp₁, hp₂⟩ := inner_sub_smul_sub_smul (x := (0 : H)) (u₁ := u₁) (u₂ := u₂)
    ((‖u₂‖ ^ 2 * -η₁ - ⟪u₁, u₂⟫_ℝ * -η₂) / gramDet)
    ((‖u₁‖ ^ 2 * -η₂ - ⟪u₁, u₂⟫_ℝ * -η₁) / gramDet)
  refine ⟨_, mem_innerProductClosedSublevelSet_iff.2 (hp₁.trans ?_).le,
    mem_innerProductClosedSublevelSet_iff.2 (hp₂.trans ?_).le⟩
  · rw [h₁, inner_zero_left]
    ring
  · rw [h₂, inner_zero_left]
    ring

/-- Proposition 29.23 (2): under the positive Gram determinant hypothesis, exactly one of the
four source case hypotheses `(i)`--`(iv)` occurs for the point `x`. -/
theorem innerProductClosedSublevelSetInter_case_partition_of_gram_det_pos
    (hdet : 0 < gramDet) :
    Xor' Case1 (Xor' Case2 (Xor' Case3 Case4)) := by
  obtain ⟨hA, hB⟩ := norm_sq_pos_of_gram_det_pos hdet
  rw [sq_abs] at hdet
  have h := xor_sign_patterns (a := ⟪x, u₁⟫_ℝ - η₁) (b := ⟪x, u₂⟫_ℝ - η₂) hA hB hdet
  simp only [sub_nonpos, gt_iff_lt, sub_pos] at h
  exact h

section CompleteSpace

variable [CompleteSpace H]

/-- The intersection of the two closed inner-product halfspaces is Chebyshev under the positive
Gram determinant hypothesis from Proposition 29.23. -/
theorem innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos
    (hdet : 0 < gramDet) :
    IsChebyshev C :=
  isChebyshev_of_nonempty_isClosed_convex
    (innerProductClosedSublevelSetInter_nonempty_of_gram_det_pos hdet)
    ((isClosed_innerProductClosedSublevelSet u₁ η₁).inter
      (isClosed_innerProductClosedSublevelSet u₂ η₂))
    ((convex_innerProductClosedSublevelSet u₁ η₁).inter
      (convex_innerProductClosedSublevelSet u₂ η₂))

/-- Proposition 29.23 (3): if `x` satisfies both halfspace inequalities, then the metric
projection onto `C` is `x`, i.e. the coefficients `ν₁` and `ν₂` are both zero. -/
theorem projectionPoint_innerProductClosedSublevelSetInter_eq_self_of_le_of_le
    (hdet : 0 < gramDet)
    (hx₁ : ⟪x, u₁⟫_ℝ ≤ η₁)
    (hx₂ : ⟪x, u₂⟫_ℝ ≤ η₂) :
    P[C, innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet] x = x := by
  have h := projectionPoint_eq_sub_smul_sub_smul (x := x) (η₁ := η₁) (η₂ := η₂)
    (innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet) (ν₁ := 0) (ν₂ := 0)
    le_rfl le_rfl
  simp only [zero_smul, sub_zero, zero_mul, forall_const] at h
  exact h hx₁ hx₂

/-- Proposition 29.23 (4): if both strict cross-inequalities from case `(ii)` hold, then the
metric projection onto `C` is `x - nu1Case2 • u₁ - nu2Case2 • u₂`. -/
theorem projectionPoint_innerProductClosedSublevelSetInter_eq_sub_of_case2
    (hdet : 0 < gramDet)
    (hx₁ :
      ‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) >
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂))
    (hx₂ :
      ‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) >
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)) :
    P[C, innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet] x =
      x - nu1Case2 • u₁ - nu2Case2 • u₂ := by
  obtain ⟨h₁, h₂⟩ := gram_solution hdet (⟪x, u₁⟫_ℝ - η₁) (⟪x, u₂⟫_ℝ - η₂)
  obtain ⟨hp₁, hp₂⟩ := inner_sub_smul_sub_smul (x := x) (u₁ := u₁) (u₂ := u₂) nu1Case2 nu2Case2
  rw [h₁, sub_sub_cancel] at hp₁
  rw [h₂, sub_sub_cancel] at hp₂
  exact projectionPoint_eq_sub_smul_sub_smul _ (div_pos (sub_pos.2 hx₁) hdet).le
    (div_pos (sub_pos.2 hx₂) hdet).le hp₁.le hp₂.le (by rw [hp₁]) (by rw [hp₂])

/-- Under the case `(ii)` hypotheses of Proposition 29.23 (4), the first coefficient
`nu1Case2` is strictly positive. -/
theorem projectionPoint_innerProductClosedSublevelSetInter_nu1_pos_of_case2
    (hdet : 0 < gramDet)
    (hx₁ :
      ‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) >
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂))
    (hx₂ :
      ‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) >
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)) :
    0 < nu1Case2 :=
  div_pos (sub_pos.2 hx₁) hdet

/-- Under the case `(ii)` hypotheses of Proposition 29.23 (4), the second coefficient
`nu2Case2` is strictly positive. -/
theorem projectionPoint_innerProductClosedSublevelSetInter_nu2_pos_of_case2
    (hdet : 0 < gramDet)
    (hx₁ :
      ‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) >
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂))
    (hx₂ :
      ‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) >
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)) :
    0 < nu2Case2 :=
  div_pos (sub_pos.2 hx₂) hdet

/-- Proposition 29.23 (5): if case `(iii)` holds, then the left coefficient vanishes, the right
coefficient is `(⟪x, u₂⟫_ℝ - η₂) / ‖u₂‖^2`, and the metric projection onto `C` is the
corresponding affine correction along `u₂`. -/
theorem projectionPoint_innerProductClosedSublevelSetInter_eq_sub_right_of_case3
    (hdet : 0 < gramDet)
    (hx₂ : ⟪x, u₂⟫_ℝ > η₂)
    (hcross :
      ‖u₂‖ ^ 2 * (⟪x, u₁⟫_ℝ - η₁) ≤
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₂⟫_ℝ - η₂)) :
    P[C, innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet] x =
        x - nu2Case3 • u₂ ∧
      0 < nu2Case3 := by
  have hB := (norm_sq_pos_of_gram_det_pos hdet).2
  have hν : 0 < nu2Case3 := div_pos (sub_pos.2 hx₂) hB
  refine ⟨?_, hν⟩
  obtain ⟨hp₁, hp₂⟩ := inner_sub_smul_sub_smul (x := x) (u₁ := u₁) (u₂ := u₂) 0 nu2Case3
  rw [zero_mul, zero_add, div_mul_eq_mul_div] at hp₁
  rw [zero_mul, zero_add, div_mul_cancel₀ _ hB.ne', sub_sub_cancel] at hp₂
  have hle : ⟪x, u₁⟫_ℝ - η₁ ≤ (⟪x, u₂⟫_ℝ - η₂) * ⟪u₁, u₂⟫_ℝ / ‖u₂‖ ^ 2 := by
    rw [le_div_iff₀ hB]
    linarith
  have h := projectionPoint_eq_sub_smul_sub_smul (η₁ := η₁) (η₂ := η₂)
    (innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet) le_rfl hν.le
    (by rw [hp₁]; linarith) hp₂.le (by rw [zero_mul, zero_mul]) (by rw [hp₂])
  rwa [zero_smul, sub_zero] at h

/-- Proposition 29.23 (6): if case `(iv)` holds, then the right coefficient vanishes, the left
coefficient is `(⟪x, u₁⟫_ℝ - η₁) / ‖u₁‖^2`, and the metric projection onto `C` is the
corresponding affine correction along `u₁`. -/
theorem projectionPoint_innerProductClosedSublevelSetInter_eq_sub_left_of_case4
    (hdet : 0 < gramDet)
    (hx₁ : ⟪x, u₁⟫_ℝ > η₁)
    (hcross :
      ‖u₁‖ ^ 2 * (⟪x, u₂⟫_ℝ - η₂) ≤
        ⟪u₁, u₂⟫_ℝ * (⟪x, u₁⟫_ℝ - η₁)) :
    P[C, innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet] x =
        x - nu1Case4 • u₁ ∧
      0 < nu1Case4 := by
  have hA := (norm_sq_pos_of_gram_det_pos hdet).1
  have hν : 0 < nu1Case4 := div_pos (sub_pos.2 hx₁) hA
  refine ⟨?_, hν⟩
  obtain ⟨hp₁, hp₂⟩ := inner_sub_smul_sub_smul (x := x) (u₁ := u₁) (u₂ := u₂) nu1Case4 0
  rw [zero_mul, add_zero, div_mul_cancel₀ _ hA.ne', sub_sub_cancel] at hp₁
  rw [zero_mul, add_zero, div_mul_eq_mul_div] at hp₂
  have hle : ⟪x, u₂⟫_ℝ - η₂ ≤ (⟪x, u₁⟫_ℝ - η₁) * ⟪u₁, u₂⟫_ℝ / ‖u₁‖ ^ 2 := by
    rw [le_div_iff₀ hA]
    linarith
  have h := projectionPoint_eq_sub_smul_sub_smul (η₁ := η₁) (η₂ := η₂)
    (innerProductClosedSublevelSetInter_isChebyshev_of_gram_det_pos hdet) hν.le le_rfl
    hp₁.le (by rw [hp₂]; linarith) (by rw [hp₁]) (by rw [zero_mul, zero_mul])
  rwa [zero_smul, sub_zero] at h

end CompleteSpace

end
