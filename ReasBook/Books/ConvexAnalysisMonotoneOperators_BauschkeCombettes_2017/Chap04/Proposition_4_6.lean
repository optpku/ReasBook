/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_1

open scoped BigOperators

universe u ι

variable {E : Type u}
variable [NormedAddCommGroup E]

/-- Helper for Proposition 4.6: a normed group carries at most one real normed space structure,
because a continuous additive map between real normed spaces is linear. -/
private lemma normedSpace_real_eq (i j : NormedSpace ℝ E) : i = j := by
  have h : i.toModule = j.toModule := Module.ext' _ _ fun r x ↦
    @map_real_smul E _ i.toModule _ _ E _ j.toModule _ _ _ (E →+ E) _ _ (AddMonoidHom.id E)
      continuous_id r x
  cases i
  cases j
  cases h
  rfl

variable {I : Type ι} [Fintype I]
variable [NormedSpace ℝ E]
variable {D : Set E}

/-- The operator obtained by taking the finite weighted average of a family of maps on a subset. -/
def weightedOperatorAverage (ω : I → ℝ) (T : I → D → E) : D → E :=
  fun x ↦ ∑ i : I, ω i • T i x

-- Proof sketch: evaluate the definition of `weightedOperatorAverage` at a point of the domain.
/-- The weighted average operator acts pointwise by the corresponding finite weighted sum. -/
@[simp] theorem weightedOperatorAverage_apply (ω : I → ℝ) (T : I → D → E) (x : D) :
    weightedOperatorAverage ω T x = ∑ i : I, ω i • T i x := rfl

/-- A convex weighted average of points of a convex set remains in that set. -/
theorem Convex.weightedOperatorAverage_mem (hD_convex : Convex ℝ D) (ω : I → ℝ)
    (T : I → D → E) (hT_mem : ∀ i x, T i x ∈ D)
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) (x : D) :
    weightedOperatorAverage ω T x ∈ D := by
  simpa [weightedOperatorAverage_apply] using
    hD_convex.sum_mem (fun i _ ↦ (hω_mem i).1.le) hω_sum (fun i _ ↦ hT_mem i x)

variable [InnerProductSpace ℝ E] [CompleteSpace E] [Nonempty I]

-- Proof sketch: apply the weighted variance identity in a real Hilbert space to the family of
-- vectors `T i x - T i y`.
/-- Proposition 4.6 (1): the squared norm of the weighted average difference equals the weighted
sum of squared norms minus the pairwise variance term. -/
theorem weightedOperatorAverage_norm_sq_eq_weighted_norm_sq_sub_pairwise
    (ω : I → ℝ) (T : I → D → E) (hT : ∀ i, IsFirmlyNonexpansiveOn (T i))
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) (x y : D) :
    ‖weightedOperatorAverage ω T x - weightedOperatorAverage ω T y‖ ^ 2 =
      ∑ i : I, ω i * ‖T i x - T i y‖ ^ 2 -
        (1 / 2 : ℝ) * ∑ i : I, ∑ j : I, ω i * ω j * ‖(T i x - T i y) - (T j x - T j y)‖ ^ 2 := by
  -- The normed space structure used by the average is the one of the inner product space.
  obtain rfl : ‹NormedSpace ℝ E› = InnerProductSpace.toNormedSpace := normedSpace_real_eq _ _
  have h := weighted_norm_sq_eq_sum_norm_sq_add_half_pairwise Finset.univ
    (fun i ↦ T i x - T i y) ω hω_sum
  have hD : weightedOperatorAverage ω T x - weightedOperatorAverage ω T y =
      ∑ i : I, ω i • (T i x - T i y) := by
    simp only [weightedOperatorAverage_apply, smul_sub, Finset.sum_sub_distrib]
  rw [hD]
  linarith

-- Proof sketch: combine the weighted variance identity with the firm nonexpansive bound for each
-- `T i` written in residual norm form.
/-- Proposition 4.6 (2): the squared norm of the weighted average difference is bounded by the
weighted firm nonexpansive estimates together with the same pairwise variance correction. -/
theorem weightedOperatorAverage_norm_sq_le_weighted_residual_sub_pairwise
    (ω : I → ℝ) (T : I → D → E) (hT : ∀ i, IsFirmlyNonexpansiveOn (T i))
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) (x y : D) :
    ‖weightedOperatorAverage ω T x - weightedOperatorAverage ω T y‖ ^ 2 ≤
      ∑ i : I, ω i *
          (‖(x : E) - y‖ ^ 2 - ‖((x : E) - T i x) - ((y : E) - T i y)‖ ^ 2) -
        (1 / 2 : ℝ) * ∑ i : I, ∑ j : I, ω i * ω j * ‖(T i x - T i y) - (T j x - T j y)‖ ^ 2 := by
  rw [weightedOperatorAverage_norm_sq_eq_weighted_norm_sq_sub_pairwise ω T hT hω_mem hω_sum x y]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hT i x y) (hω_mem i).1.le) _

-- Proof sketch: apply the weighted variance identity to the residuals as well, and combine it with
-- the previous estimate. Equality fails in general: take one operator, `T x = x / 2`.
/-- Proposition 4.6 (3): the weighted average satisfies the firm nonexpansive inequality with an
additional pairwise correction term. -/
theorem weightedOperatorAverage_norm_sq_le_sub_residual_sub_pairwise
    (ω : I → ℝ) (T : I → D → E) (hT : ∀ i, IsFirmlyNonexpansiveOn (T i))
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) (x y : D) :
    ‖weightedOperatorAverage ω T x - weightedOperatorAverage ω T y‖ ^ 2 ≤
      ‖(x : E) - y‖ ^ 2 -
        ‖((x : E) - weightedOperatorAverage ω T x) -
          ((y : E) - weightedOperatorAverage ω T y)‖ ^ 2 -
        ∑ i : I, ∑ j : I, ω i * ω j * ‖(T i x - T i y) - (T j x - T j y)‖ ^ 2 := by
  obtain rfl : ‹NormedSpace ℝ E› = InnerProductSpace.toNormedSpace := normedSpace_real_eq _ _
  have hbound :=
    weightedOperatorAverage_norm_sq_le_weighted_residual_sub_pairwise ω T hT hω_mem hω_sum x y
  have hres := weighted_norm_sq_eq_sum_norm_sq_add_half_pairwise Finset.univ
    (fun i ↦ ((x : E) - T i x) - ((y : E) - T i y)) ω hω_sum
  -- The residual of the average is the average of the residuals, because the weights sum to `1`.
  have hR : ((x : E) - weightedOperatorAverage ω T x) - ((y : E) - weightedOperatorAverage ω T y) =
      ∑ i : I, ω i • (((x : E) - T i x) - ((y : E) - T i y)) := by
    simp only [weightedOperatorAverage_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hω_sum, one_smul]
  -- Differences of residuals have the same norms as differences of images.
  have hpair : ∀ i j : I,
      ‖(((x : E) - T i x) - ((y : E) - T i y)) - (((x : E) - T j x) - ((y : E) - T j y))‖ =
        ‖(T i x - T i y) - (T j x - T j y)‖ := by
    intro i j
    rw [← norm_neg]
    congr 1
    abel
  have hsum : ∑ i : I, ω i * (‖(x : E) - y‖ ^ 2 - ‖((x : E) - T i x) - ((y : E) - T i y)‖ ^ 2) =
      ‖(x : E) - y‖ ^ 2 - ∑ i : I, ω i * ‖((x : E) - T i x) - ((y : E) - T i y)‖ ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hω_sum, one_mul]
  simp only [hpair] at hres
  rw [hR]
  linarith

-- Proof sketch: drop the nonnegative double-sum correction term from the preceding inequality.
/-- Companion bridge: the firm nonexpansiveness conclusion of Proposition 4.6 (4) unfolds to the
displayed residual inequality. -/
theorem weightedOperatorAverage_norm_sq_le_sub_residual
    (ω : I → ℝ) (T : I → D → E) (hT : ∀ i, IsFirmlyNonexpansiveOn (T i))
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) (x y : D) :
    ‖weightedOperatorAverage ω T x - weightedOperatorAverage ω T y‖ ^ 2 ≤
      ‖(x : E) - y‖ ^ 2 -
        ‖((x : E) - weightedOperatorAverage ω T x) -
          ((y : E) - weightedOperatorAverage ω T y)‖ ^ 2 :=
  (weightedOperatorAverage_norm_sq_le_sub_residual_sub_pairwise ω T hT hω_mem hω_sum x y).trans
    (sub_le_self _ (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hω_mem i).1.le (hω_mem j).1.le) (sq_nonneg _)))

/-- Proposition 4.6 (4): the weighted average of firmly nonexpansive operators is firmly
nonexpansive. -/
theorem weightedOperatorAverage_isFirmlyNonexpansiveOn
    (ω : I → ℝ) (T : I → D → E) (hT : ∀ i, IsFirmlyNonexpansiveOn (T i))
    (hω_mem : ∀ i, ω i ∈ Set.Ioc (0 : ℝ) 1) (hω_sum : ∑ i : I, ω i = 1) :
    IsFirmlyNonexpansiveOn (weightedOperatorAverage ω T) := by
  intro x y
  exact weightedOperatorAverage_norm_sq_le_sub_residual ω T hT hω_mem hω_sum x y
