/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_2
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_4_2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Slope
import ReasLib.Analysis.Convergence.RRate
import Mathlib.Tactic.Recall

noncomputable section

open Filter

-- This file keeps only the convergence-order constant and the Chapter 2 source-facing theorem
-- that the recursive owner `quadraticInterpolationSequence` has textbook order
-- `quadraticInterpolationOrder` in the local small-error regime supported by the source proof.

/-- The convergence-order constant for three-point quadratic interpolation, characterized by
`t ^ 3 = t + 1` and lying in `Set.Icc (1 : ℝ) 2`. It is approximately `1.32`. -/
def quadraticInterpolationOrder : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc (1 : ℝ) 2 ∧ t ^ (3 : ℕ) ≤ t + 1}

/-- The constant `quadraticInterpolationOrder` lies in `Set.Icc (1 : ℝ) 2`. -/
theorem quadraticInterpolationOrder_mem_Icc :
    quadraticInterpolationOrder ∈ Set.Icc (1 : ℝ) 2 := by
  let s : Set ℝ := {t : ℝ | t ∈ Set.Icc (1 : ℝ) 2 ∧ t ^ (3 : ℕ) ≤ t + 1}
  have hs_nonempty : s.Nonempty := by
    -- The defining set is nonempty because `1` satisfies the interval and cubic constraints.
    refine ⟨1, ?_⟩
    simp [s]
  have hs_bdd : BddAbove s := by
    -- The interval constraint gives the uniform upper bound `2`.
    refine ⟨2, ?_⟩
    intro t ht
    exact ht.1.2
  have hs_closed : IsClosed s := by
    -- The defining set is the intersection of a closed interval and a closed sublevel set.
    have hineq : IsClosed {t : ℝ | t ^ (3 : ℕ) ≤ t + 1} := by
      exact isClosed_le (by continuity) (by continuity)
    have hs_closed' : IsClosed (Set.Icc (1 : ℝ) 2 ∩ {t : ℝ | t ^ (3 : ℕ) ≤ t + 1}) := by
      exact isClosed_Icc.inter hineq
    convert hs_closed' using 1
    ext t
    simp [s, and_assoc]
  -- The supremum of a nonempty closed bounded subset of `ℝ` lies back in that set.
  have hs_sup_mem : quadraticInterpolationOrder ∈ s := by
    simpa [quadraticInterpolationOrder, s] using
      hs_closed.csSup_mem hs_nonempty hs_bdd
  exact hs_sup_mem.1

/-- The constant `quadraticInterpolationOrder` is the real root of `t ^ 3 = t + 1`
in `Set.Icc (1 : ℝ) 2`. -/
theorem quadraticInterpolationOrder_isRoot :
    quadraticInterpolationOrder ^ (3 : ℕ) = quadraticInterpolationOrder + 1 := by
  let s : Set ℝ := {t : ℝ | t ∈ Set.Icc (1 : ℝ) 2 ∧ t ^ (3 : ℕ) ≤ t + 1}
  have hs_nonempty : s.Nonempty := by
    -- The `sSup` set still contains `1`.
    refine ⟨1, ?_⟩
    simp [s]
  have hs_bdd : BddAbove s := by
    -- Every member of the defining set is bounded above by `2`.
    refine ⟨2, ?_⟩
    intro t ht
    exact ht.1.2
  have hp_mem : quadraticInterpolationOrder ∈ s := by
    -- Reuse the closed-set `sSup` membership route from the interval lemma.
    have hs_closed : IsClosed s := by
      have hineq : IsClosed {t : ℝ | t ^ (3 : ℕ) ≤ t + 1} := by
        exact isClosed_le (by continuity) (by continuity)
      have hs_closed' : IsClosed (Set.Icc (1 : ℝ) 2 ∩ {t : ℝ | t ^ (3 : ℕ) ≤ t + 1}) := by
        exact isClosed_Icc.inter hineq
      convert hs_closed' using 1
      ext t
      simp [s, and_assoc]
    simpa [quadraticInterpolationOrder, s] using
      hs_closed.csSup_mem hs_nonempty hs_bdd
  have hp_le : quadraticInterpolationOrder ^ (3 : ℕ) ≤ quadraticInterpolationOrder + 1 := hp_mem.2
  apply le_antisymm hp_le
  by_contra hlt
  have hlt' : quadraticInterpolationOrder ^ (3 : ℕ) < quadraticInterpolationOrder + 1 := by
    exact lt_of_not_ge hlt
  let g : ℝ → ℝ := fun t ↦ t ^ (3 : ℕ) - t - 1
  have hp_mem_Icc : quadraticInterpolationOrder ∈ Set.Icc (1 : ℝ) 2 :=
    quadraticInterpolationOrder_mem_Icc
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g quadraticInterpolationOrder) (g 2) := by
    -- Strict negativity at the supremum and positivity at `2` put `0` between the endpoint values.
    constructor
    · dsimp [g]
      linarith
    · norm_num [g]
  have hg_cont : Continuous g := by
    -- The cubic-minus-affine polynomial is continuous on `ℝ`.
    continuity
  have hroot_image :
      (0 : ℝ) ∈ g '' Set.Icc quadraticInterpolationOrder 2 := by
    exact intermediate_value_Icc hp_mem_Icc.2 hg_cont.continuousOn hzero_mem
  rcases hroot_image with ⟨y, hyIcc, hy_zero⟩
  have hy_ne : y ≠ quadraticInterpolationOrder := by
    -- The new root cannot coincide with the strictly negative left endpoint value.
    intro hy_eq
    have : g quadraticInterpolationOrder = 0 := by simpa [g, hy_eq] using hy_zero
    dsimp [g] at this
    linarith
  have hlt_sup_y : quadraticInterpolationOrder < y := lt_of_le_of_ne hyIcc.1 hy_ne.symm
  have hy_mem_Icc : y ∈ Set.Icc (1 : ℝ) 2 := by
    -- The intermediate-value root still lies in the ambient interval `[1, 2]`.
    exact ⟨le_trans hp_mem_Icc.1 hyIcc.1, hyIcc.2⟩
  have hy_mem : y ∈ s := by
    -- A root of `g` satisfies the defining inequality of the `sSup` set.
    refine ⟨hy_mem_Icc, ?_⟩
    dsimp [g] at hy_zero
    nlinarith [hy_zero]
  have hy_le_sup : y ≤ quadraticInterpolationOrder := le_csSup hs_bdd hy_mem
  linarith

/-- The quadratic interpolation convergence-order constant satisfies
`1 ≤ quadraticInterpolationOrder`. -/
theorem quadraticInterpolationOrder_one_le :
    1 ≤ quadraticInterpolationOrder := by
  -- Project the left endpoint constraint from the interval membership lemma.
  exact quadraticInterpolationOrder_mem_Icc.1

/-- The quadratic interpolation convergence-order constant is strictly larger than `1`. -/
theorem quadraticInterpolationOrder_one_lt :
    1 < quadraticInterpolationOrder := by
  -- Equality with `1` would contradict the cubic root identity `p ^ 3 = p + 1`.
  have hroot := quadraticInterpolationOrder_isRoot
  have hone_le : 1 ≤ quadraticInterpolationOrder := quadraticInterpolationOrder_one_le
  by_contra hnot_lt
  have hone_eq : quadraticInterpolationOrder = 1 := le_antisymm (not_lt.mp hnot_lt) hone_le
  rw [hone_eq] at hroot
  norm_num at hroot

/-- The quadratic interpolation convergence-order constant is strictly smaller than `2`. -/
theorem quadraticInterpolationOrder_lt_two :
    quadraticInterpolationOrder < 2 := by
  -- Equality with `2` also contradicts the cubic root identity `p ^ 3 = p + 1`.
  have hroot := quadraticInterpolationOrder_isRoot
  have hle_two : quadraticInterpolationOrder ≤ 2 := quadraticInterpolationOrder_mem_Icc.2
  by_contra hnot_lt
  have hEq : quadraticInterpolationOrder = 2 := le_antisymm hle_two (not_lt.mp hnot_lt)
  rw [hEq] at hroot
  norm_num at hroot

/-- Helper for Chapter02 Theorem 2.4.3: the defining cubic identity also gives the reciprocal
normal form `quadraticInterpolationOrder ^ 2 - 1 = 1 / quadraticInterpolationOrder`. -/
lemma quadraticInterpolationOrder_sq_sub_one_eq_inv :
    quadraticInterpolationOrder ^ (2 : ℕ) - 1 = 1 / quadraticInterpolationOrder := by
  have hp_ne : quadraticInterpolationOrder ≠ 0 := by
    linarith [quadraticInterpolationOrder_one_lt]
  -- Repackage `p ^ 3 = p + 1` by dividing through the positive factor `p`.
  apply (eq_div_iff hp_ne).2
  calc
    (quadraticInterpolationOrder ^ (2 : ℕ) - 1) * quadraticInterpolationOrder
        = quadraticInterpolationOrder ^ (3 : ℕ) - quadraticInterpolationOrder := by
            ring_nf
    _ = 1 := by
          linarith [quadraticInterpolationOrder_isRoot]

/-- Helper for Chapter02 Theorem 2.4.3: the reciprocal form shows the plastic-order damping
coefficient `quadraticInterpolationOrder ^ 2 - 1` lies strictly between `0` and `1`. -/
lemma quadraticInterpolationOrder_sq_sub_one_pos :
    0 < quadraticInterpolationOrder ^ (2 : ℕ) - 1 := by
  -- The reciprocal normal form is positive because `quadraticInterpolationOrder > 1`.
  rw [quadraticInterpolationOrder_sq_sub_one_eq_inv]
  have hp_pos : 0 < quadraticInterpolationOrder := by
    linarith [quadraticInterpolationOrder_one_lt]
  exact one_div_pos.mpr hp_pos

/-- Helper for Chapter02 Theorem 2.4.3: the same reciprocal form keeps the damping coefficient
strictly below `1`, which is the contraction input for the future two-step log recurrence. -/
lemma quadraticInterpolationOrder_sq_sub_one_lt_one :
    quadraticInterpolationOrder ^ (2 : ℕ) - 1 < 1 := by
  -- Rewrite to the reciprocal normal form, then use `quadraticInterpolationOrder > 1`.
  rw [quadraticInterpolationOrder_sq_sub_one_eq_inv]
  have hp_gt_one : 1 < quadraticInterpolationOrder := quadraticInterpolationOrder_one_lt
  simpa [one_div] using inv_lt_one_of_one_lt₀ hp_gt_one

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic form coefficient
`3 * quadraticInterpolationOrder^2 / 4 - 1` is positive. This is the exact positivity needed
to turn the plastic-order two-step affine recurrence into a coercive energy. -/
lemma quadraticInterpolationOrder_twoStepEnergyCoeff_pos :
    0 < (3 : ℝ) * quadraticInterpolationOrder ^ (2 : ℕ) / 4 - 1 := by
  have hp_lt_three : quadraticInterpolationOrder < 3 := by
    linarith [quadraticInterpolationOrder_lt_two]
  have hp_sq_gt : (4 : ℝ) / 3 < quadraticInterpolationOrder ^ (2 : ℕ) := by
    have hroot := quadraticInterpolationOrder_isRoot
    have hp_pos : 0 < quadraticInterpolationOrder := by
      linarith [quadraticInterpolationOrder_one_lt]
    nlinarith
  nlinarith

/-- The Chapter 1 `R`-rate parameter attached to the quadratic interpolation order constant. -/
def quadraticInterpolationRRateOrder : RRateOrder :=
  RRateOrder.ofGtOne quadraticInterpolationOrder quadraticInterpolationOrder_one_lt

/-- `IsValidQuadraticInterpolationRun φ αStar α` records that every three-point interpolation
window of the generated run `α` is genuinely defined for formula `(2.4.25)`: the nodes are
pairwise distinct and the quadratic-interpolation denominator is nonzero at every step. This
rules out the totalized post-hit windows that are outside the source formula's domain. -/
structure IsValidQuadraticInterpolationRun
    (φ : ℝ → ℝ) (αStar : ℝ) (α : ℕ → ℝ) : Prop where
  left_ne_middle : ∀ k : ℕ, α k ≠ α (k + 1)
  left_ne_right : ∀ k : ℕ, α k ≠ α (k + 2)
  middle_ne_right : ∀ k : ℕ, α (k + 1) ≠ α (k + 2)
  stepDenominator_ne_zero :
    ∀ k : ℕ,
      quadraticInterpolationStepDenominator φ (α k) (α (k + 1)) (α (k + 2)) ≠ 0

/-- Helper for Chapter02 Theorem 2.4.3: after clearing the common interpolation denominator,
`quadraticInterpolationStepDenominator` becomes the source-facing alternating linear combination
of the sampled function values. -/
lemma quadraticInterpolationStepDenominator_mul_commonDenominator
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) =
      φ a₁ * (a₂ - a₃) + φ a₂ * (a₃ - a₁) + φ a₃ * (a₁ - a₂) := by
  have h21 : a₂ ≠ a₁ := h12.symm
  have h31 : a₃ ≠ a₁ := h13.symm
  have h32 : a₃ ≠ a₂ := h23.symm
  -- Clear the common interpolation denominator to expose the alternating linear combination.
  unfold quadraticInterpolationStepDenominator
  field_simp [h12, h13, h23, h21, h31, h32]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation denominator is the second
divided-difference normal form
`(slope φ a₁ a₂ - slope φ a₂ a₃) / (a₁ - a₃)`. -/
lemma quadraticInterpolationStepDenominator_eq_slopeDifferenceQuotient
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      (slope φ a₁ a₂ - slope φ a₂ a₃) / (a₁ - a₃) := by
  have hQ_ne : (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃) ≠ 0 := by
    -- Pairwise distinct nodes keep the common three-point denominator nonzero.
    exact
      mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
        (sub_ne_zero.mpr h23)
  have hslope12 : slope φ a₁ a₂ = (φ a₂ - φ a₁) / (a₂ - a₁) := slope_def_field φ a₁ a₂
  have hslope23 : slope φ a₂ a₃ = (φ a₃ - φ a₂) / (a₃ - a₂) := slope_def_field φ a₂ a₃
  -- Rewrite both slope terms once, clear the common denominator, and normalize algebraically.
  apply mul_right_cancel₀ hQ_ne
  calc
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) =
      φ a₁ * (a₂ - a₃) + φ a₂ * (a₃ - a₁) + φ a₃ * (a₁ - a₂) := by
        simpa using quadraticInterpolationStepDenominator_mul_commonDenominator h12 h13 h23
    _ =
      ((slope φ a₁ a₂ - slope φ a₂ a₃) / (a₁ - a₃)) *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) := by
          rw [hslope12, hslope23]
          field_simp [h12, h13, h23, h12.symm, h23.symm]
          ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: the same common-denominator normalization turns
`quadraticInterpolationStepNumerator` into the weighted alternating sum appearing in the source
rewrite of `(2.4.25)`. -/
lemma quadraticInterpolationStepNumerator_mul_commonDenominator
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepNumerator φ a₁ a₂ a₃ *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) =
      φ a₁ * (a₂ + a₃) * (a₂ - a₃) +
        φ a₂ * (a₃ + a₁) * (a₃ - a₁) +
        φ a₃ * (a₁ + a₂) * (a₁ - a₂) := by
  have h21 : a₂ ≠ a₁ := h12.symm
  have h31 : a₃ ≠ a₁ := h13.symm
  have h32 : a₃ ≠ a₂ := h23.symm
  -- The numerator has the same common denominator, so one `field_simp` step reaches the source
  -- polynomial normal form.
  unfold quadraticInterpolationStepNumerator
  field_simp [h12, h13, h23, h21, h31, h32]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: after clearing the active interpolation denominator and
the common three-point denominator, the centered quadratic-interpolation step matches the exact
source numerator from `(2.4.30)` and `(2.4.31)`. -/
lemma quadraticInterpolationStep_centered_mul_commonDenominator
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0) :
    2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) *
        (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) =
      φ a₁ * (2 * αStar - (a₂ + a₃)) * (a₂ - a₃) +
        φ a₂ * (2 * αStar - (a₃ + a₁)) * (a₃ - a₁) +
        φ a₃ * (2 * αStar - (a₁ + a₂)) * (a₁ - a₂) := by
  let D := quadraticInterpolationStepDenominator φ a₁ a₂ a₃
  let N := quadraticInterpolationStepNumerator φ a₁ a₂ a₃
  let Q := (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)
  have hD :
      D * Q = φ a₁ * (a₂ - a₃) + φ a₂ * (a₃ - a₁) + φ a₃ * (a₁ - a₂) := by
    -- First normalize the denominator owner once, so later rewrites stay at the source level.
    simpa [D, Q] using
      quadraticInterpolationStepDenominator_mul_commonDenominator h12 h13 h23
  have hN :
      N * Q =
        φ a₁ * (a₂ + a₃) * (a₂ - a₃) +
          φ a₂ * (a₃ + a₁) * (a₃ - a₁) +
          φ a₃ * (a₁ + a₂) * (a₁ - a₂) := by
    -- Then normalize the numerator owner in the same common-denominator form.
    simpa [N, Q] using
      quadraticInterpolationStepNumerator_mul_commonDenominator h12 h13 h23
  have hstep :
      quadraticInterpolationStep φ a₁ a₂ a₃ = (1 / 2 : ℝ) * N / D := by
    simp [quadraticInterpolationStep, D, N]
  -- Route correction: package the raw `(2.4.25)` algebra here, so the main theorem only has to
  -- supply the Taylor remainder bridge and asymptotic recurrence.
  calc
    2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * Q *
        (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) =
        2 * αStar * (D * Q) - N * Q := by
          rw [hstep]
          simp [D]
          field_simp [hdenom]
    _ =
        2 * αStar *
            (φ a₁ * (a₂ - a₃) + φ a₂ * (a₃ - a₁) + φ a₃ * (a₁ - a₂)) -
          (φ a₁ * (a₂ + a₃) * (a₂ - a₃) +
            φ a₂ * (a₃ + a₁) * (a₃ - a₁) +
            φ a₃ * (a₁ + a₂) * (a₁ - a₂)) := by
          rw [hD, hN]
    _ =
        φ a₁ * (2 * αStar - (a₂ + a₃)) * (a₂ - a₃) +
          φ a₂ * (2 * αStar - (a₃ + a₁)) * (a₃ - a₁) +
          φ a₃ * (2 * αStar - (a₁ + a₂)) * (a₁ - a₂) := by
          ring

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic interpolant determined by the three sampled
values has leading coefficient `quadraticInterpolationStepDenominator` and derivative root
`quadraticInterpolationStep`. -/
def quadraticInterpolationInterpolant
    (φ : ℝ → ℝ) (a₁ a₂ a₃ : ℝ) : ℝ → ℝ :=
  fun x ↦
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * x ^ 2 -
      quadraticInterpolationStepNumerator φ a₁ a₂ a₃ * x +
      (φ a₁ - quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * a₁ ^ 2 +
        quadraticInterpolationStepNumerator φ a₁ a₂ a₃ * a₁)

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation denominator depends linearly
on the sampled function values. -/
lemma quadraticInterpolationStepDenominator_add
    {φ ψ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationStepDenominator (fun x ↦ φ x + ψ x) a₁ a₂ a₃ =
      quadraticInterpolationStepDenominator φ a₁ a₂ a₃ +
        quadraticInterpolationStepDenominator ψ a₁ a₂ a₃ := by
  -- Unfold the denominator once and collect the three sample-wise linear contributions.
  unfold quadraticInterpolationStepDenominator
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the denominator also respects pointwise negation of the
sampled function. -/
lemma quadraticInterpolationStepDenominator_neg
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationStepDenominator (fun x ↦ -φ x) a₁ a₂ a₃ =
      -quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
  -- Negating every sampled value negates the full alternating denominator combination.
  unfold quadraticInterpolationStepDenominator
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the denominator is linear with respect to pointwise
subtraction of the sampled function. -/
lemma quadraticInterpolationStepDenominator_sub
    {φ ψ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationStepDenominator (fun x ↦ φ x - ψ x) a₁ a₂ a₃ =
      quadraticInterpolationStepDenominator φ a₁ a₂ a₃ -
        quadraticInterpolationStepDenominator ψ a₁ a₂ a₃ := by
  -- Rewrite subtraction as addition with a negated function, then reuse linearity.
  have hadd :
      quadraticInterpolationStepDenominator (fun x ↦ φ x + -ψ x) a₁ a₂ a₃ =
        quadraticInterpolationStepDenominator φ a₁ a₂ a₃ +
          quadraticInterpolationStepDenominator (fun x ↦ -ψ x) a₁ a₂ a₃ :=
    quadraticInterpolationStepDenominator_add
  have hneg :
      quadraticInterpolationStepDenominator (fun x ↦ -ψ x) a₁ a₂ a₃ =
        -quadraticInterpolationStepDenominator ψ a₁ a₂ a₃ :=
    quadraticInterpolationStepDenominator_neg
  simpa [sub_eq_add_neg, hneg] using hadd

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation numerator is linear in the
sampled function values. -/
lemma quadraticInterpolationStepNumerator_add
    {φ ψ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationStepNumerator (fun x ↦ φ x + ψ x) a₁ a₂ a₃ =
      quadraticInterpolationStepNumerator φ a₁ a₂ a₃ +
        quadraticInterpolationStepNumerator ψ a₁ a₂ a₃ := by
  -- The numerator has the same sample-wise linear dependence as the denominator.
  unfold quadraticInterpolationStepNumerator
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the numerator respects pointwise negation of the sampled
function. -/
lemma quadraticInterpolationStepNumerator_neg
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationStepNumerator (fun x ↦ -φ x) a₁ a₂ a₃ =
      -quadraticInterpolationStepNumerator φ a₁ a₂ a₃ := by
  -- Negating each sampled value negates the weighted numerator combination as well.
  unfold quadraticInterpolationStepNumerator
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the numerator is linear with respect to pointwise
subtraction of the sampled function. -/
lemma quadraticInterpolationStepNumerator_sub
    {φ ψ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationStepNumerator (fun x ↦ φ x - ψ x) a₁ a₂ a₃ =
      quadraticInterpolationStepNumerator φ a₁ a₂ a₃ -
        quadraticInterpolationStepNumerator ψ a₁ a₂ a₃ := by
  -- Rewrite subtraction as addition with a negated function, then reuse the additive API.
  have hadd :
      quadraticInterpolationStepNumerator (fun x ↦ φ x + -ψ x) a₁ a₂ a₃ =
        quadraticInterpolationStepNumerator φ a₁ a₂ a₃ +
          quadraticInterpolationStepNumerator (fun x ↦ -ψ x) a₁ a₂ a₃ :=
    quadraticInterpolationStepNumerator_add
  have hneg :
      quadraticInterpolationStepNumerator (fun x ↦ -ψ x) a₁ a₂ a₃ =
        -quadraticInterpolationStepNumerator ψ a₁ a₂ a₃ :=
    quadraticInterpolationStepNumerator_neg
  simpa [sub_eq_add_neg, hneg] using hadd

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic interpolant depends linearly on the
sampled function values. -/
lemma quadraticInterpolationInterpolant_add
    {φ ψ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationInterpolant (fun x ↦ φ x + ψ x) a₁ a₂ a₃ =
      fun x ↦
        quadraticInterpolationInterpolant φ a₁ a₂ a₃ x +
          quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x := by
  -- Expand the interpolant coefficients and reuse linearity of the numerator and denominator.
  funext x
  simp [quadraticInterpolationInterpolant, quadraticInterpolationStepDenominator_add,
    quadraticInterpolationStepNumerator_add]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic interpolant respects pointwise negation of
the sampled function. -/
lemma quadraticInterpolationInterpolant_neg
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationInterpolant (fun x ↦ -φ x) a₁ a₂ a₃ =
      fun x ↦ -quadraticInterpolationInterpolant φ a₁ a₂ a₃ x := by
  -- Negating the sampled function negates every interpolant coefficient.
  funext x
  simp [quadraticInterpolationInterpolant, quadraticInterpolationStepDenominator_neg,
    quadraticInterpolationStepNumerator_neg]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the interpolant is linear with respect to pointwise
subtraction of the sampled function. -/
lemma quadraticInterpolationInterpolant_sub
    {φ ψ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationInterpolant (fun x ↦ φ x - ψ x) a₁ a₂ a₃ =
      fun x ↦
        quadraticInterpolationInterpolant φ a₁ a₂ a₃ x -
          quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x := by
  -- Rewrite subtraction as addition with a negated function, then reuse linearity.
  have hadd :
      quadraticInterpolationInterpolant (fun x ↦ φ x + -ψ x) a₁ a₂ a₃ =
        fun x ↦
          quadraticInterpolationInterpolant φ a₁ a₂ a₃ x +
            quadraticInterpolationInterpolant (fun x ↦ -ψ x) a₁ a₂ a₃ x :=
    quadraticInterpolationInterpolant_add
  calc
    quadraticInterpolationInterpolant (fun x ↦ φ x - ψ x) a₁ a₂ a₃
        = quadraticInterpolationInterpolant (fun x ↦ φ x + (-ψ x)) a₁ a₂ a₃ := by
            rfl
    _ = fun x ↦
          quadraticInterpolationInterpolant φ a₁ a₂ a₃ x +
            quadraticInterpolationInterpolant (fun x ↦ -ψ x) a₁ a₂ a₃ x := hadd
    _ = fun x ↦
          quadraticInterpolationInterpolant φ a₁ a₂ a₃ x -
            quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x := by
            funext x
            rw [quadraticInterpolationInterpolant_neg]
            ring

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic interpolant matches the left sample value
exactly. -/
lemma quadraticInterpolationInterpolant_apply_left
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    quadraticInterpolationInterpolant φ a₁ a₂ a₃ a₁ = φ a₁ := by
  -- The constant term was chosen so the interpolant is normalized at `a₁`.
  simp [quadraticInterpolationInterpolant]

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic interpolant also matches the middle sample
value. -/
lemma quadraticInterpolationInterpolant_apply_middle
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationInterpolant φ a₁ a₂ a₃ a₂ = φ a₂ := by
  -- Clear the interpolation denominators once and normalize the resulting polynomial identity.
  unfold quadraticInterpolationInterpolant quadraticInterpolationStepDenominator
    quadraticInterpolationStepNumerator
  field_simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: the same interpolant matches the right sample value. -/
lemma quadraticInterpolationInterpolant_apply_right
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationInterpolant φ a₁ a₂ a₃ a₃ = φ a₃ := by
  -- The right sample value follows from the same one-shot denominator clearing.
  unfold quadraticInterpolationInterpolant quadraticInterpolationStepDenominator
    quadraticInterpolationStepNumerator
  field_simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: differentiating the interpolant gives the affine owner
whose zero is `quadraticInterpolationStep`. -/
lemma deriv_quadraticInterpolationInterpolant
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    deriv (quadraticInterpolationInterpolant φ a₁ a₂ a₃) =
      fun x ↦
        2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * x -
          quadraticInterpolationStepNumerator φ a₁ a₂ a₃ := by
  let D := quadraticInterpolationStepDenominator φ a₁ a₂ a₃
  let N := quadraticInterpolationStepNumerator φ a₁ a₂ a₃
  let C := φ a₁ - D * a₁ ^ 2 + N * a₁
  have hpoly :
      quadraticInterpolationInterpolant φ a₁ a₂ a₃ =
        fun x : ℝ ↦ D * x ^ 2 - N * x + C := by
    -- Freeze the coefficient spelling once so the derivative proof stays syntactic.
    funext x
    simp [quadraticInterpolationInterpolant, D, N, C]
  rw [hpoly]
  funext x
  have hsquareRaw : HasDerivAt (id * id) (x + x) x := by
    simpa using (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hsquare : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    -- Repackage the product rule as the derivative of the square function.
    convert hsquareRaw using 1
    · funext y
      simp [pow_two]
    · ring
  have hderiv :
      HasDerivAt (fun y : ℝ ↦ D * y ^ 2 - N * y + C) (2 * D * x - N) x := by
    -- The interpolant derivative is affine because the coefficients are constant in `x`.
    simpa [sub_eq_add_neg, D, N, C, two_mul, mul_add, add_mul, mul_comm, mul_left_comm,
      mul_assoc] using
      ((hsquare.const_mul D).sub ((hasDerivAt_id x).const_mul N)).add_const C
  simpa using hderiv.deriv

/-- Helper for Chapter02 Theorem 2.4.3: the interpolant has constant second derivative
`2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃`. -/
lemma iteratedDerivTwo_quadraticInterpolationInterpolant
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    iteratedDeriv 2 (quadraticInterpolationInterpolant φ a₁ a₂ a₃) =
      fun _ ↦ 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
  -- Differentiate the affine first-derivative owner once more.
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    deriv_quadraticInterpolationInterpolant]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic interpolant has vanishing third derivative,
so higher-order local remainder bounds can be transferred back to `φ` alone. -/
lemma iteratedDerivThree_quadraticInterpolationInterpolant
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    iteratedDeriv 3 (quadraticInterpolationInterpolant φ a₁ a₂ a₃) = fun _ ↦ 0 := by
  -- Differentiate the constant second-derivative owner once more.
  rw [iteratedDeriv_succ, iteratedDerivTwo_quadraticInterpolationInterpolant]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.3: the same quadratic owner also has vanishing fourth
derivative, so any quartic remainder term in the interpolation error comes entirely from `φ`. -/
lemma iteratedDerivFour_quadraticInterpolationInterpolant
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ} :
    iteratedDeriv 4 (quadraticInterpolationInterpolant φ a₁ a₂ a₃) = fun _ ↦ 0 := by
  -- One more derivative of the zero third-derivative owner still vanishes identically.
  rw [iteratedDeriv_succ, iteratedDerivThree_quadraticInterpolationInterpolant]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation step is exactly the critical
point of the quadratic interpolant. -/
lemma deriv_quadraticInterpolationInterpolant_at_step
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0) :
    deriv (quadraticInterpolationInterpolant φ a₁ a₂ a₃)
        (quadraticInterpolationStep φ a₁ a₂ a₃) = 0 := by
  -- Substitute the explicit derivative owner and the textbook step formula `(2.4.25)`.
  rw [deriv_quadraticInterpolationInterpolant, quadraticInterpolationStep]
  field_simp [hdenom]
  ring

namespace StepDenominator

/-- Helper for Chapter02 Theorem 2.4.3: on an ordered interpolation window, the quadratic
interpolation denominator is half of the second derivative at an intermediate point. -/
lemma eq_halfIteratedDerivTwo_of_lt
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (h_smooth : ContDiff ℝ 2 φ) :
    ∃ ξ ∈ Set.Ioo a₁ a₃,
      quadraticInterpolationStepDenominator φ a₁ a₂ a₃ = iteratedDeriv 2 φ ξ / 2 := by
  let p := quadraticInterpolationInterpolant φ a₁ a₂ a₃
  let g : ℝ → ℝ := φ - p
  have h13 : a₁ ≠ a₃ := by
    linarith
  have hp_smooth : ContDiff ℝ 2 p := by
    -- The interpolant is a quadratic polynomial with constant coefficients in `x`.
    dsimp only [p]
    fun_prop [quadraticInterpolationInterpolant]
  have hg_smooth : ContDiff ℝ 2 g := by
    -- The interpolation error inherits the same `C²` regularity.
    change ContDiff ℝ 2 (fun x ↦ φ x - p x)
    exact h_smooth.sub hp_smooth
  have hg_left : g a₁ = 0 := by
    -- The interpolation error vanishes at the left node because the interpolant matches `φ`.
    simp [g, p, quadraticInterpolationInterpolant_apply_left]
  have hg_middle : g a₂ = 0 := by
    -- The same exact interpolation property holds at the middle node.
    simpa [g] using
      sub_eq_zero.mpr
        (quadraticInterpolationInterpolant_apply_middle h12.ne h13 h23.ne).symm
  have hg_right : g a₃ = 0 := by
    -- And likewise at the right node.
    simpa [g] using
      sub_eq_zero.mpr
        (quadraticInterpolationInterpolant_apply_right h12.ne h13 h23.ne).symm
  obtain ⟨c₁, hc₁, hc₁zero⟩ :=
    exists_deriv_eq_zero h12 hg_smooth.continuous.continuousOn
      (by simpa [hg_left] using hg_middle.symm)
  obtain ⟨c₂, hc₂, hc₂zero⟩ :=
    exists_deriv_eq_zero h23 hg_smooth.continuous.continuousOn
      (by simpa [hg_middle] using hg_right.symm)
  have hc12 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hg_deriv_cont : Continuous (deriv g) := by
    -- A `C²` interpolation error has continuous first derivative.
    simpa [iteratedDeriv_one] using hg_smooth.continuous_iteratedDeriv 1 (by decide)
  obtain ⟨ξ, hξ, hξzero⟩ :=
    exists_deriv_eq_zero hc12 hg_deriv_cont.continuousOn
      (by simpa [hc₁zero] using hc₂zero.symm)
  have hsub :
      iteratedDeriv 2 g ξ = iteratedDeriv 2 φ ξ - iteratedDeriv 2 p ξ := by
    -- Rewrite the second derivative of the interpolation error as the difference of the two
    -- second derivatives.
    simpa [g] using iteratedDeriv_sub h_smooth.contDiffAt hp_smooth.contDiffAt
  have hp_second :
      iteratedDeriv 2 p ξ = 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
    -- The interpolant has constant second derivative equal to twice the denominator owner.
    simpa [p] using
      congrArg (fun f : ℝ → ℝ ↦ f ξ) iteratedDerivTwo_quadraticInterpolationInterpolant
  have hsecond_zero :
      iteratedDeriv 2 g ξ = 0 := by
    -- The second Rolle step gives a point where the second derivative of the error vanishes.
    simpa [iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_one] using hξzero
  have hdenom_eq :
      quadraticInterpolationStepDenominator φ a₁ a₂ a₃ = iteratedDeriv 2 φ ξ / 2 := by
    -- Substitute the vanishing second derivative of the error and solve the resulting scalar
    -- identity.
    have hcore :
        iteratedDeriv 2 φ ξ - 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ = 0 := by
      calc
        iteratedDeriv 2 φ ξ - 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
            iteratedDeriv 2 φ ξ - iteratedDeriv 2 p ξ := by rw [hp_second]
        _ = iteratedDeriv 2 g ξ := by rw [hsub]
        _ = 0 := hsecond_zero
    linarith
  refine ⟨ξ, ?_, hdenom_eq⟩
  -- The second Rolle witness lies between `c₁` and `c₂`, hence inside the full node interval.
  exact ⟨lt_trans hc₁.1 hξ.1, lt_trans hξ.2 hc₂.2⟩

end StepDenominator

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation denominator is invariant
under swapping the first two sample nodes. -/
lemma quadraticInterpolationStepDenominator_swap12
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      quadraticInterpolationStepDenominator φ a₂ a₁ a₃ := by
  -- The denominator is the symmetric second divided difference of the three sample values.
  unfold quadraticInterpolationStepDenominator
  field_simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation denominator is invariant
under swapping the last two sample nodes. -/
lemma quadraticInterpolationStepDenominator_swap23
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      quadraticInterpolationStepDenominator φ a₁ a₃ a₂ := by
  -- The same symmetric normal form survives the last-two-node swap.
  unfold quadraticInterpolationStepDenominator
  field_simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation denominator is invariant
under swapping the outer sample nodes. -/
lemma quadraticInterpolationStepDenominator_swap13
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      quadraticInterpolationStepDenominator φ a₃ a₂ a₁ := by
  -- The outer-node swap preserves the same symmetric second divided difference.
  unfold quadraticInterpolationStepDenominator
  field_simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic-interpolation denominator is invariant
under cyclic permutation of the sample nodes. -/
lemma quadraticInterpolationStepDenominator_cycle
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      quadraticInterpolationStepDenominator φ a₂ a₃ a₁ := by
  -- Cycling the three nodes preserves the same common-denominator normal form.
  unfold quadraticInterpolationStepDenominator
  field_simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
  ring_nf

namespace StepDenominator

/-- Helper for Chapter02 Theorem 2.4.3: for any pairwise-distinct interpolation window, the
quadratic-interpolation denominator is half of the second derivative at some point of the convex
hull of the three sample nodes. -/
lemma eq_halfIteratedDerivTwo_atHull
    {φ : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 2 φ) :
    ∃ ξ ∈ Set.uIcc (min a₁ (min a₂ a₃)) (max a₁ (max a₂ a₃)),
      quadraticInterpolationStepDenominator φ a₁ a₂ a₃ = iteratedDeriv 2 φ ξ / 2 := by
  let lower : ℝ := min a₁ (min a₂ a₃)
  let upper : ℝ := max a₁ (max a₂ a₃)
  have hLowerUpper : lower ≤ upper := by
    -- The convex-hull endpoints are ordered because `lower ≤ a₁ ≤ upper`.
    dsimp [lower, upper]
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  have hHull {l r ξ : ℝ} (hlow : lower ≤ l) (hhigh : r ≤ upper)
      (hξ : ξ ∈ Set.Ioo l r) : ξ ∈ Set.uIcc lower upper := by
    -- Any point between an ordered pair of sample nodes lies in the full three-point convex hull.
    have hξIcc : ξ ∈ Set.Icc lower upper := ⟨le_trans hlow hξ.1.le, le_trans hξ.2.le hhigh⟩
    simpa [Set.uIcc, min_eq_left hLowerUpper, max_eq_right hLowerUpper] using hξIcc
  -- Route correction: the ordered Rolle proof already exists, so the missing interface is just a
  -- permutation transport from an arbitrary valid window to one of the six strict orders.
  rcases lt_or_gt_of_ne h12 with h12lt | h21lt
  · by_cases h23lt : a₂ < a₃
    · rcases eq_halfIteratedDerivTwo_of_lt h12lt h23lt h_smooth with ⟨ξ, hξ, hEq⟩
      refine ⟨ξ, hHull
        (by simp [lower])
        (by simp [upper])
        hξ, hEq⟩
    · have h32lt : a₃ < a₂ := lt_of_le_of_ne (le_of_not_gt h23lt) h23.symm
      by_cases h13lt : a₁ < a₃
      · rcases eq_halfIteratedDerivTwo_of_lt h13lt h32lt h_smooth with ⟨ξ, hξ, hEq⟩
        refine ⟨ξ, hHull
          (by simp [lower])
          (by simp [upper])
          hξ, ?_⟩
        simpa using (quadraticInterpolationStepDenominator_swap23 h12 h13 h23).trans hEq
      · have h31lt : a₃ < a₁ := lt_of_le_of_ne (le_of_not_gt h13lt) h13.symm
        rcases eq_halfIteratedDerivTwo_of_lt h31lt h12lt h_smooth with ⟨ξ, hξ, hEq⟩
        have hperm1 :
            quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
              quadraticInterpolationStepDenominator φ a₂ a₃ a₁ :=
          quadraticInterpolationStepDenominator_cycle h12 h13 h23
        have hperm2 :
            quadraticInterpolationStepDenominator φ a₂ a₃ a₁ =
              quadraticInterpolationStepDenominator φ a₃ a₁ a₂ :=
          quadraticInterpolationStepDenominator_cycle h23 h12.symm h13.symm
        refine ⟨ξ, hHull
          (by simp [lower])
          (by simp [upper])
          hξ, hperm1.trans (hperm2.trans hEq)⟩
  · by_cases h13lt : a₁ < a₃
    · by_cases h23lt : a₂ < a₃
      · rcases eq_halfIteratedDerivTwo_of_lt h21lt h13lt h_smooth with ⟨ξ, hξ, hEq⟩
        refine ⟨ξ, hHull
          (by simp [lower])
          (by simp [upper])
          hξ, ?_⟩
        simpa using (quadraticInterpolationStepDenominator_swap12 h12 h13 h23).trans hEq
      · have h32lt : a₃ < a₂ := lt_of_le_of_ne (le_of_not_gt h23lt) h23.symm
        rcases eq_halfIteratedDerivTwo_of_lt h13lt h32lt h_smooth with ⟨ξ, hξ, hEq⟩
        refine ⟨ξ, hHull
          (by simp [lower])
          (by simp [upper])
          hξ, ?_⟩
        simpa using (quadraticInterpolationStepDenominator_swap23 h12 h13 h23).trans hEq
    · have h31lt : a₃ < a₁ := lt_of_le_of_ne (le_of_not_gt h13lt) h13.symm
      by_cases h23lt : a₂ < a₃
      · rcases eq_halfIteratedDerivTwo_of_lt h23lt h31lt h_smooth with ⟨ξ, hξ, hEq⟩
        refine ⟨ξ, hHull
          (by simp [lower])
          (by simp [upper])
          hξ,
          (quadraticInterpolationStepDenominator_cycle h12 h13 h23).trans hEq⟩
      · have h32lt : a₃ < a₂ := lt_of_le_of_ne (le_of_not_gt h23lt) h23.symm
        rcases eq_halfIteratedDerivTwo_of_lt h32lt h21lt h_smooth with ⟨ξ, hξ, hEq⟩
        refine ⟨ξ, hHull
          (by simp [lower])
          (by simp [upper])
          hξ, ?_⟩
        simpa using (quadraticInterpolationStepDenominator_swap13 h12 h13 h23).trans hEq

end StepDenominator

/-- Helper for Chapter02 Theorem 2.4.3: inside the local derivative-control basin, the
quadratic-interpolation denominator stays uniformly away from zero by the local curvature lower
bound. -/
lemma quadraticInterpolationStepDenominator_abs_lowerBound_ofLocalCurvature
    {φ : ℝ → ℝ} {αStar δ m M3 M4 a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 2 φ)
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4)
    (ha₁ : |a₁ - αStar| < δ)
    (ha₂ : |a₂ - αStar| < δ)
    (ha₃ : |a₃ - αStar| < δ) :
    m / 2 ≤ |quadraticInterpolationStepDenominator φ a₁ a₂ a₃| := by
  have hLowerUpper : min a₁ (min a₂ a₃) ≤ max a₁ (max a₂ a₃) := by
    -- The three-point convex hull is nonempty because `min ≤ a₁ ≤ max`.
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  rcases StepDenominator.eq_halfIteratedDerivTwo_atHull h12 h13 h23 h_smooth with
    ⟨ξ, hξ, hEq⟩
  have hξIcc : ξ ∈ Set.Icc (min a₁ (min a₂ a₃)) (max a₁ (max a₂ a₃)) := by
    -- Convert the convex-hull witness to the usual ordered interval because `min ≤ max`.
    simpa [Set.uIcc, min_eq_left hLowerUpper, max_eq_right hLowerUpper] using hξ
  have ha₁I : a₁ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
    -- Rewrite the absolute-value hypothesis as the expected two-sided interval bound.
    rw [abs_lt] at ha₁
    constructor <;> linarith
  have ha₂I : a₂ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
    -- The second sample lies in the same symmetric basin by the same absolute-value rewrite.
    rw [abs_lt] at ha₂
    constructor <;> linarith
  have ha₃I : a₃ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
    -- And likewise for the third sample.
    rw [abs_lt] at ha₃
    constructor <;> linarith
  have hmin : αStar - δ ≤ min a₁ (min a₂ a₃) := by
    -- Every sample point lies in the basin, so the left hull endpoint does too.
    exact le_min ha₁I.1 (le_min ha₂I.1 ha₃I.1)
  have hmax : max a₁ (max a₂ a₃) ≤ αStar + δ := by
    -- The same interval containment bounds the right hull endpoint.
    exact max_le ha₁I.2 (max_le ha₂I.2 ha₃I.2)
  have hξBasin : ξ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
    -- Any convex-hull witness of the three samples remains in the same local basin.
    exact ⟨le_trans hmin hξIcc.1, le_trans hξIcc.2 hmax⟩
  have hBound := hLocalBounds ξ hξBasin
  -- The Rolle witness identifies the denominator with half of the local second derivative.
  rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right hBound.1 (by norm_num)

/-- Helper for Chapter02 Theorem 2.4.3: a valid interpolation window supplies the
pairwise-distinct node data and the nonzero step denominator needed by the centered-step
identity. -/
lemma IsValidQuadraticInterpolationRun.windowData
    {φ : ℝ → ℝ} {αStar : ℝ} {α : ℕ → ℝ}
    (hvalid : IsValidQuadraticInterpolationRun φ αStar α) {k : ℕ} :
    α k ≠ α (k + 1) ∧
      α k ≠ α (k + 2) ∧
      α (k + 1) ≠ α (k + 2) ∧
      quadraticInterpolationStepDenominator φ (α k) (α (k + 1)) (α (k + 2)) ≠ 0 := by
  -- Unpack the four validity fields once so the main proof can stay at the centered-step level.
  exact ⟨hvalid.left_ne_middle k, hvalid.left_ne_right k, hvalid.middle_ne_right k,
    hvalid.stepDenominator_ne_zero k⟩

/-- Helper for Chapter02 Theorem 2.4.3: if the generated sequence never hits `αStar` from index
`2` onward, then the whole tail is eventually disjoint from `αStar`. -/
lemma eventually_ne_of_quadraticInterpolation_noHitTail
    {α : ℕ → ℝ} {αStar : ℝ}
    (h_nohit : ∀ k : ℕ, α (k + 2) ≠ αStar) :
    ∀ᶠ k in atTop, α k ≠ αStar := by
  -- Shift the no-hit hypothesis down to an eventual tail beginning at index `2`.
  refine Filter.eventually_atTop.2 ?_
  refine ⟨2, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h_nohit m

/-- Helper for Chapter02 Theorem 2.4.3: the scalar error sequence `|α k - αStar|` is eventually
strictly positive on any tail that avoids the stationary point. -/
lemma eventually_pos_error_of_quadraticInterpolation_noHitTail
    {α : ℕ → ℝ} {αStar : ℝ}
    (h_nohit : ∀ k : ℕ, α (k + 2) ≠ αStar) :
    ∀ᶠ k in atTop, 0 < |α k - αStar| := by
  -- Convert the eventual non-hitting tail into positivity of the absolute-value error.
  filter_upwards
      [eventually_ne_of_quadraticInterpolation_noHitTail
        h_nohit] with k hk
  exact abs_pos.mpr (sub_ne_zero.mpr hk)

/-- Helper for Chapter02 Theorem 2.4.3: the centered cubic monomial `ρ * (x - αStar)^3`
is stationary at `αStar`. -/
lemma deriv_stationaryCubicMonomial_at_center
    {αStar ρ : ℝ} :
    deriv (fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ)) αStar = 0 := by
  -- The cubic factor has a double zero in its derivative at the center.
  simp

/-- Helper for Chapter02 Theorem 2.4.3: the centered quadratic monomial has vanishing third
derivative. -/
lemma iteratedDerivThree_stationaryQuadraticMonomial
    {αStar A : ℝ} :
    iteratedDeriv 3 (fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ)) = fun _ ↦ 0 := by
  -- Differentiating the centered quadratic monomial three times annihilates it identically.
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  funext x
  simp [pow_two]

/-- Helper for Chapter02 Theorem 2.4.3: the centered quadratic monomial also has vanishing
fourth derivative. -/
lemma iteratedDerivFour_stationaryQuadraticMonomial
    {αStar A : ℝ} :
    iteratedDeriv 4 (fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ)) = fun _ ↦ 0 := by
  -- One more derivative after the vanishing third derivative still gives the zero function.
  rw [iteratedDeriv_succ, iteratedDerivThree_stationaryQuadraticMonomial]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.3: the third derivative of the centered cubic monomial is
the constant function `6 * ρ`. -/
lemma iteratedDerivThree_stationaryCubicMonomial
    {αStar ρ : ℝ} :
    iteratedDeriv 3 (fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ)) = fun _ ↦ 6 * ρ := by
  -- Differentiate the cubic monomial three times and normalize the coefficients once.
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  funext x
  simp [pow_two]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the centered cubic monomial has vanishing fourth
derivative. -/
lemma iteratedDerivFour_stationaryCubicMonomial
    {αStar ρ : ℝ} :
    iteratedDeriv 4 (fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ)) = fun _ ↦ 0 := by
  -- One more derivative of the constant third derivative vanishes identically.
  rw [iteratedDeriv_succ, iteratedDerivThree_stationaryCubicMonomial]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.3: the frozen stationary cubic Taylor model
`fun x ↦ c + A * (x - αStar)^2 + ρ * (x - αStar)^3` is stationary at `αStar`. -/
lemma deriv_stationaryCubicTaylorModel_at_center
    {αStar c A ρ : ℝ} :
    deriv (fun x : ℝ ↦ c + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)) αStar = 0 := by
  -- Differentiate the constant, quadratic, and cubic pieces explicitly at the Taylor center.
  have hquad_diff : DifferentiableAt ℝ (fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ)) αStar := by
    fun_prop
  have hcubic_diff : DifferentiableAt ℝ (fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ)) αStar := by
    fun_prop
  have hsplit :
      (fun x : ℝ ↦ c + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)) =
        fun x : ℝ ↦ c + ((A * (x - αStar) ^ (2 : ℕ)) + ρ * (x - αStar) ^ (3 : ℕ)) := by
    funext x
    ring
  have hsum :
      deriv (fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)) αStar =
        deriv (fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ)) αStar +
          deriv (fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ)) αStar := by
    change
      deriv
          ((fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ)) +
            fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ))
          αStar =
        deriv (fun x : ℝ ↦ A * (x - αStar) ^ (2 : ℕ)) αStar +
          deriv (fun x : ℝ ↦ ρ * (x - αStar) ^ (3 : ℕ)) αStar
    exact deriv_add hquad_diff hcubic_diff
  rw [hsplit]
  rw [deriv_const_add, hsum]
  simp [deriv_stationaryCubicMonomial_at_center]

/-- Helper for Chapter02 Theorem 2.4.3: the same frozen stationary cubic Taylor model has
constant third derivative `6 * ρ`. -/
lemma iteratedDerivThree_stationaryCubicTaylorModel
    {αStar c A ρ : ℝ} :
    iteratedDeriv 3
        (fun x : ℝ ↦ c + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)) =
      fun _ ↦ 6 * ρ := by
  funext x
  have hquad_cd : ContDiffAt ℝ 3 (fun y : ℝ ↦ A * (y - αStar) ^ (2 : ℕ)) x := by
    fun_prop
  have hcubic_cd : ContDiffAt ℝ 3 (fun y : ℝ ↦ ρ * (y - αStar) ^ (3 : ℕ)) x := by
    fun_prop
  calc
    iteratedDeriv 3 (fun y : ℝ ↦ c + A * (y - αStar) ^ (2 : ℕ) + ρ * (y - αStar) ^ (3 : ℕ)) x
        =
          iteratedDeriv 3
            (fun y : ℝ ↦ A * (y - αStar) ^ (2 : ℕ) + ρ * (y - αStar) ^ (3 : ℕ)) x := by
              simpa [add_assoc] using iteratedDeriv_const_add (by norm_num) c
    _ =
          iteratedDeriv 3 (fun y : ℝ ↦ A * (y - αStar) ^ (2 : ℕ)) x +
            iteratedDeriv 3 (fun y : ℝ ↦ ρ * (y - αStar) ^ (3 : ℕ)) x := by
              exact iteratedDeriv_add hquad_cd hcubic_cd
    _ = 0 + 6 * ρ := by
          rw [show iteratedDeriv 3 (fun y : ℝ ↦ A * (y - αStar) ^ (2 : ℕ)) x = 0 by
                simpa using
                  congrArg (fun f : ℝ → ℝ ↦ f x)
                    iteratedDerivThree_stationaryQuadraticMonomial]
          rw [show iteratedDeriv 3 (fun y : ℝ ↦ ρ * (y - αStar) ^ (3 : ℕ)) x = 6 * ρ by
                simpa using
                  congrArg (fun f : ℝ → ℝ ↦ f x)
                    iteratedDerivThree_stationaryCubicMonomial]
    _ = 6 * ρ := by ring

/-- Helper for Chapter02 Theorem 2.4.3: the same frozen stationary cubic Taylor model has
vanishing fourth derivative. -/
lemma iteratedDerivFour_stationaryCubicTaylorModel
    {αStar c A ρ : ℝ} :
    iteratedDeriv 4
        (fun x : ℝ ↦ c + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)) =
      fun _ ↦ 0 := by
  -- One more derivative after the constant third derivative annihilates the full Taylor model.
  rw [iteratedDeriv_succ, iteratedDerivThree_stationaryCubicTaylorModel]
  funext x
  simp

/-- Helper for Chapter02 Theorem 2.4.3: a `C⁴` objective with
`iteratedDeriv 2 φ αStar ≠ 0` has one symmetric neighborhood of `αStar` where the second
derivative stays uniformly away from `0` and the third and fourth derivatives are uniformly
bounded. -/
lemma quadraticInterpolationLocalDerivativeBounds
    {φ : ℝ → ℝ} {αStar : ℝ}
    (h_smooth : ContDiff ℝ 4 φ)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0) :
    ∃ δ > 0, ∃ m > 0, ∃ M3 > 0, ∃ M4 > 0,
      ∀ x ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ x| ∧
          |iteratedDeriv 3 φ x| ≤ M3 ∧
          |iteratedDeriv 4 φ x| ≤ M4 := by
  have hcont2 : Continuous (iteratedDeriv 2 φ) := by
    -- The second derivative is continuous because `φ` is `C⁴`.
    simpa using h_smooth.continuous_iteratedDeriv 2 (by decide)
  have hcont3 : Continuous (iteratedDeriv 3 φ) := by
    -- The same `C⁴` hypothesis gives continuity of the third derivative.
    simpa using h_smooth.continuous_iteratedDeriv 3 (by decide)
  have hcont4 : Continuous (iteratedDeriv 4 φ) := by
    -- The fourth derivative is also continuous on `ℝ`.
    simpa using h_smooth.continuous_iteratedDeriv 4 (by decide)
  let m : ℝ := |iteratedDeriv 2 φ αStar| / 2
  have hm_pos : 0 < m := by
    -- Half of the nonzero second-derivative magnitude is still positive.
    dsimp [m]
    have hAbsPos : 0 < |iteratedDeriv 2 φ αStar| := abs_pos.mpr h_nondegenerate
    linarith
  obtain ⟨δ0, hδ0_pos, hδ0⟩ :=
    Metric.continuousAt_iff.mp hcont2.continuousAt m hm_pos
  let δ : ℝ := δ0 / 2
  have hδ_pos : 0 < δ := by
    -- Shrink the continuity radius so closed-ball estimates stay strictly inside it.
    dsimp [δ]
    linarith
  have hcont3_Icc :
      ContinuousOn (fun x ↦ iteratedDeriv 3 φ x) (Set.Icc (αStar - δ) (αStar + δ)) :=
    hcont3.continuousOn
  have hcont4_Icc :
      ContinuousOn (fun x ↦ iteratedDeriv 4 φ x) (Set.Icc (αStar - δ) (αStar + δ)) :=
    hcont4.continuousOn
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont3_Icc with ⟨M3, hM3⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont4_Icc with ⟨M4, hM4⟩
  refine ⟨δ, hδ_pos, m, hm_pos, max M3 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), max M4 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  have hx_abs : |x - αStar| ≤ δ := by
    -- Membership in the symmetric interval is equivalent to the expected error bound.
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hx_dist_lt : dist x αStar < δ0 := by
    -- The closed-ball radius `δ = δ0 / 2` keeps every point strictly inside the continuity ball.
    rw [Real.dist_eq]
    dsimp [δ] at hx_abs
    linarith
  have hclose :
      |iteratedDeriv 2 φ x - iteratedDeriv 2 φ αStar| < m := by
    -- Apply continuity of the second derivative at `αStar` on the shrunken interval.
    simpa [Real.dist_eq, m] using hδ0 hx_dist_lt
  have habs_close :
      |(|iteratedDeriv 2 φ x| - |iteratedDeriv 2 φ αStar|)| < m := by
    -- Absolute values inherit the same small-ball control.
    exact lt_of_le_of_lt (abs_abs_sub_abs_le_abs_sub _ _) hclose
  have hm_lower : m ≤ |iteratedDeriv 2 φ x| := by
    -- The absolute-value control keeps `|iteratedDeriv 2 φ x|` above half the center value.
    have hleft : -m < |iteratedDeriv 2 φ x| - |iteratedDeriv 2 φ αStar| :=
      (abs_lt.mp habs_close).1
    dsimp [m] at hleft ⊢
    nlinarith
  refine ⟨hm_lower, ?_, ?_⟩
  · exact le_trans (hM3 x hx) (le_max_left _ _)
  · exact le_trans (hM4 x hx) (le_max_left _ _)

/-- Helper for Chapter02 Theorem 2.4.3: an absolute-error bound places a point inside the
closed symmetric interval around `αStar`. -/
lemma mem_Icc_of_abs_sub_lt
    {x αStar δ : ℝ}
    (hx : |x - αStar| < δ) :
    x ∈ Set.Icc (αStar - δ) (αStar + δ) := by
  -- Rewriting the absolute bound as two one-sided inequalities exposes the interval membership.
  rw [abs_lt] at hx
  constructor <;> linarith

/-- Helper for Chapter02 Theorem 2.4.3: the local derivative-control package can be invoked from
an absolute-error hypothesis instead of an interval-membership hypothesis. -/
lemma quadraticInterpolationLocalDerivativeBounds_apply_of_abs_lt
    {φ : ℝ → ℝ} {αStar δ m M3 M4 x : ℝ}
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4)
    (hx : |x - αStar| < δ) :
    m ≤ |iteratedDeriv 2 φ x| ∧
      |iteratedDeriv 3 φ x| ≤ M3 ∧
      |iteratedDeriv 4 φ x| ≤ M4 := by
  -- Convert the absolute-error hypothesis to the interval form expected by the basin lemma.
  exact hLocalBounds x (mem_Icc_of_abs_sub_lt hx)

/-- Helper for Chapter02 Theorem 2.4.3: a `C⁴` sample value inside the derivative-control basin
admits the exact quadratic Taylor model around `αStar` with a cubic remainder coefficient bounded
by `M3 / 6`. -/
lemma quadraticInterpolationSampleQuadraticModel
    {φ : ℝ → ℝ} {αStar δ M3 x : ℝ}
    (h_smooth : ContDiff ℝ 4 φ)
    (hThirdBound :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        |iteratedDeriv 3 φ y| ≤ M3)
    (hx : |x - αStar| < δ) :
    ∃ ρ : ℝ,
      |ρ| ≤ M3 / 6 ∧
        φ x =
          φ αStar + deriv φ αStar * (x - αStar) +
            (iteratedDeriv 2 φ αStar / 2) * (x - αStar)^2 + ρ * (x - αStar)^3 := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg (x - αStar)) hx
  by_cases hxeq : x = αStar
  · have hα_mem : αStar ∈ Set.Icc (αStar - δ) (αStar + δ) := by
      -- The basin radius is positive, so the center point lies in the symmetric interval.
      constructor <;> linarith
    have hM3_nonneg : 0 ≤ M3 := le_trans (abs_nonneg _) (hThirdBound αStar hα_mem)
    refine ⟨0, ?_, ?_⟩
    · -- The zero remainder coefficient satisfies the same local bound.
      simpa using (show 0 ≤ M3 / 6 by exact div_nonneg hM3_nonneg (by norm_num))
    · -- At the center point the quadratic model collapses to the exact value `φ αStar`.
      simp [hxeq]
  · have hxne : αStar ≠ x := fun h ↦ hxeq h.symm
    have h_smooth3 : ContDiff ℝ 3 φ := h_smooth.of_le (by norm_num)
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hxne h_smooth3.contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc αStar x) := by
      -- The closed interval between `αStar` and `x` is a `UniqueDiffOn` set after orienting the
      -- endpoints by their order.
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · simpa [Set.uIcc, min_eq_left hlt.le, max_eq_right hlt.le] using uniqueDiffOn_Icc hlt
      · simpa [Set.uIcc, min_eq_right hgt.le, max_eq_left hgt.le] using uniqueDiffOn_Icc hgt
    have hcont1 : ContDiffAt ℝ 1 φ αStar := (h_smooth.of_le (by norm_num)).contDiffAt
    have hcont2 : ContDiffAt ℝ 2 φ αStar := (h_smooth.of_le (by norm_num)).contDiffAt
    have hiter1 :
        iteratedDerivWithin 1 φ (Set.uIcc αStar x) αStar = deriv φ αStar := by
      -- Replace the interval derivative by the ordinary derivative at the Taylor center.
      simpa [iteratedDeriv_one] using
        iteratedDerivWithin_eq_iteratedDeriv hu hcont1 (by simp)
    have hiter2 :
        iteratedDerivWithin 2 φ (Set.uIcc αStar x) αStar = iteratedDeriv 2 φ αStar := by
      -- Do the same replacement for the quadratic Taylor coefficient.
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv hu hcont2 (by simp)
    refine ⟨iteratedDeriv 3 φ ξ / 6, ?_, ?_⟩
    · have hξ_mem : ξ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
        -- The Lagrange point lies on the segment between `αStar` and `x`, hence inside the same
        -- symmetric basin that already contains `x`.
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hξIcc : ξ ∈ Set.Icc αStar x := by
            simpa [Set.uIcc, Set.uIoo, min_eq_left hlt.le, max_eq_right hlt.le] using
              (Set.uIoo_subset_uIcc_self hξ)
          have hxIcc : x ∈ Set.Icc (αStar - δ) (αStar + δ) := mem_Icc_of_abs_sub_lt hx
          constructor
          · linarith [hξIcc.1]
          · exact le_trans hξIcc.2 hxIcc.2
        · have hξIcc : ξ ∈ Set.Icc x αStar := by
            simpa [Set.uIcc, Set.uIoo, min_eq_right hgt.le, max_eq_left hgt.le] using
              (Set.uIoo_subset_uIcc_self hξ)
          have hxIcc : x ∈ Set.Icc (αStar - δ) (αStar + δ) := mem_Icc_of_abs_sub_lt hx
          constructor
          · exact le_trans hxIcc.1 hξIcc.1
          · linarith [hξIcc.2]
      have hξ_bound : |iteratedDeriv 3 φ ξ| ≤ M3 := hThirdBound ξ hξ_mem
      -- The remainder coefficient is exactly the third derivative divided by `3! = 6`.
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact div_le_div_of_nonneg_right hξ_bound (by norm_num)
    · have hrem' := hrem
      -- Expand the Taylor polynomial once and substitute the ordinary derivatives at `αStar`.
      norm_num [taylor_within_apply, hiter1, hiter2] at hrem'
      linarith

/-- Helper for Chapter02 Theorem 2.4.3: at a stationary point `αStar`, the local quadratic Taylor
model drops the linear term and keeps the same bounded cubic remainder coefficient. -/
lemma quadraticInterpolationSampleQuadraticModelOfStationary
    {φ : ℝ → ℝ} {αStar δ M3 x : ℝ}
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (hThirdBound :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        |iteratedDeriv 3 φ y| ≤ M3)
    (hx : |x - αStar| < δ) :
    ∃ ρ : ℝ,
      |ρ| ≤ M3 / 6 ∧
        φ x =
          φ αStar + (iteratedDeriv 2 φ αStar / 2) * (x - αStar)^2 + ρ * (x - αStar)^3 := by
  rcases quadraticInterpolationSampleQuadraticModel h_smooth hThirdBound hx with
    ⟨ρ, hρ, hEq⟩
  -- Specializing the exact Taylor model at a stationary point removes the linear term.
  refine ⟨ρ, hρ, ?_⟩
  simpa [h_stationary] using hEq

/-- Helper for Chapter02 Theorem 2.4.3: a `C⁴` sample value inside the derivative-control basin
admits the stationary third-order Taylor model around `αStar` with a quartic remainder
coefficient bounded by `M4 / 24`. -/
lemma quadraticInterpolationSampleCubicModelOfStationary
    {φ : ℝ → ℝ} {αStar δ M4 x : ℝ}
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (hFourthBound :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        |iteratedDeriv 4 φ y| ≤ M4)
    (hx : |x - αStar| < δ) :
    ∃ σ : ℝ,
      |σ| ≤ M4 / 24 ∧
        φ x =
          φ αStar +
            (iteratedDeriv 2 φ αStar / 2) * (x - αStar)^2 +
            (iteratedDeriv 3 φ αStar / 6) * (x - αStar)^3 +
            σ * (x - αStar)^4 := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg (x - αStar)) hx
  by_cases hxeq : x = αStar
  · have hα_mem : αStar ∈ Set.Icc (αStar - δ) (αStar + δ) := by
      -- The center point lies in the symmetric basin once the radius is positive.
      constructor <;> linarith
    have hM4_nonneg : 0 ≤ M4 := le_trans (abs_nonneg _) (hFourthBound αStar hα_mem)
    refine ⟨0, ?_, ?_⟩
    · -- The zero quartic coefficient satisfies the same local bound.
      simpa using (show 0 ≤ M4 / 24 by exact div_nonneg hM4_nonneg (by norm_num))
    · -- At the center point every higher-order error term vanishes identically.
      simp [hxeq]
  · have hxne : αStar ≠ x := fun h ↦ hxeq h.symm
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hxne h_smooth.contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc αStar x) := by
      -- Orient the closed interval between `αStar` and `x` so interval derivatives match the
      -- ordinary derivatives at the Taylor center.
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · simpa [Set.uIcc, min_eq_left hlt.le, max_eq_right hlt.le] using uniqueDiffOn_Icc hlt
      · simpa [Set.uIcc, min_eq_right hgt.le, max_eq_left hgt.le] using uniqueDiffOn_Icc hgt
    have hcont1 : ContDiffAt ℝ 1 φ αStar := (h_smooth.of_le (by norm_num)).contDiffAt
    have hcont2 : ContDiffAt ℝ 2 φ αStar := (h_smooth.of_le (by norm_num)).contDiffAt
    have hcont3 : ContDiffAt ℝ 3 φ αStar := (h_smooth.of_le (by norm_num)).contDiffAt
    have hiter1 :
        iteratedDerivWithin 1 φ (Set.uIcc αStar x) αStar = deriv φ αStar := by
      -- Replace the interval derivative by the ordinary derivative at the Taylor center.
      simpa [iteratedDeriv_one] using
        iteratedDerivWithin_eq_iteratedDeriv hu hcont1 (by simp)
    have hiter2 :
        iteratedDerivWithin 2 φ (Set.uIcc αStar x) αStar = iteratedDeriv 2 φ αStar := by
      -- Do the same replacement for the quadratic coefficient.
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv hu hcont2 (by simp)
    have hiter3 :
        iteratedDerivWithin 3 φ (Set.uIcc αStar x) αStar = iteratedDeriv 3 φ αStar := by
      -- The cubic coefficient is also computed by the ordinary iterated derivative at `αStar`.
      simpa using
        iteratedDerivWithin_eq_iteratedDeriv hu hcont3 (by simp)
    refine ⟨iteratedDeriv 4 φ ξ / 24, ?_, ?_⟩
    · have hξ_mem : ξ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
        -- The Lagrange point stays on the segment from `αStar` to `x`, hence inside the same
        -- symmetric basin that already contains `x`.
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hξIcc : ξ ∈ Set.Icc αStar x := by
            simpa [Set.uIcc, Set.uIoo, min_eq_left hlt.le, max_eq_right hlt.le] using
              (Set.uIoo_subset_uIcc_self hξ)
          have hxIcc : x ∈ Set.Icc (αStar - δ) (αStar + δ) := mem_Icc_of_abs_sub_lt hx
          constructor
          · linarith [hξIcc.1]
          · exact le_trans hξIcc.2 hxIcc.2
        · have hξIcc : ξ ∈ Set.Icc x αStar := by
            simpa [Set.uIcc, Set.uIoo, min_eq_right hgt.le, max_eq_left hgt.le] using
              (Set.uIoo_subset_uIcc_self hξ)
          have hxIcc : x ∈ Set.Icc (αStar - δ) (αStar + δ) := mem_Icc_of_abs_sub_lt hx
          constructor
          · exact le_trans hxIcc.1 hξIcc.1
          · linarith [hξIcc.2]
      have hξ_bound : |iteratedDeriv 4 φ ξ| ≤ M4 := hFourthBound ξ hξ_mem
      -- The quartic remainder coefficient is exactly the fourth derivative divided by `4! = 24`.
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      exact div_le_div_of_nonneg_right hξ_bound (by norm_num)
    · have hrem' := hrem
      -- Expand the third-order Taylor polynomial and substitute the ordinary derivatives at
      -- `αStar`.
      norm_num [taylor_within_apply, hiter1, hiter2, hiter3] at hrem'
      -- Rearranging the remainder identity produces the exact stationary cubic Taylor model.
      rw [h_stationary] at hrem'
      ring_nf at hrem' ⊢
      linarith

/-- Helper for Chapter02 Theorem 2.4.3: the quadratic part of the three-point sample model
contributes the source denominator factor
`-(e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)`. -/
lemma quadraticInterpolationSecondOrderDenominatorIdentity
    {A e₁ e₂ e₃ : ℝ} :
    A * e₁^2 * (e₃ - e₂) + A * e₂^2 * (e₁ - e₃) + A * e₃^2 * (e₂ - e₁) =
      -A * (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) := by
  -- This is the quadratic core of the common-denominator expansion in error coordinates.
  ring

/-- Helper for Chapter02 Theorem 2.4.3: the pure quadratic part cancels completely in the
centered-step numerator, so only the cubic Taylor remainders contribute to the leading error
term. -/
lemma quadraticInterpolationSecondOrderCenteredNumeratorCancellation
    {A e₁ e₂ e₃ : ℝ} :
    -A * e₁^2 * (e₂^2 - e₃^2) -
        A * e₂^2 * (e₃^2 - e₁^2) -
        A * e₃^2 * (e₁^2 - e₂^2) = 0 := by
  -- The quadratic Taylor terms vanish after the centered alternating sum is expanded.
  ring

/-- Helper for Chapter02 Theorem 2.4.3: if the three sample values share the same stationary
quadratic Taylor model around `αStar`, then the interpolation denominator is exactly the quadratic
coefficient. -/
lemma quadraticInterpolationStepDenominator_of_stationaryQuadraticModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hφ1 : φ a₁ = φ αStar + A * (a₁ - αStar) ^ 2)
    (hφ2 : φ a₂ = φ αStar + A * (a₂ - αStar) ^ 2)
    (hφ3 : φ a₃ = φ αStar + A * (a₃ - αStar) ^ 2) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ = A := by
  have h21 : a₂ ≠ a₁ := h12.symm
  have h31 : a₃ ≠ a₁ := h13.symm
  have h32 : a₃ ≠ a₂ := h23.symm
  -- Normalize the denominator directly from the shared quadratic sample model.
  unfold quadraticInterpolationStepDenominator
  rw [hφ1, hφ2, hφ3]
  field_simp [h12, h13, h23, h21, h31, h32]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: if the three sample values share one cubic remainder
coefficient in the stationary Taylor model around `αStar`, then the interpolation denominator is
the quadratic coefficient plus the expected linear error correction. -/
lemma quadraticInterpolationStepDenominator_of_stationaryCubicModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hφ1 : φ a₁ = φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3)
    (hφ2 : φ a₂ = φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3)
    (hφ3 : φ a₃ = φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      A + ρ * ((a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar)) := by
  have h21 : a₂ ≠ a₁ := h12.symm
  have h31 : a₃ ≠ a₁ := h13.symm
  have h32 : a₃ ≠ a₂ := h23.symm
  -- Route correction: for denominator control, the stable normal form comes from a single
  -- shared cubic remainder coefficient rather than three unrelated sample-side coefficients.
  unfold quadraticInterpolationStepDenominator
  rw [hφ1, hφ2, hφ3]
  field_simp [h12, h13, h23, h21, h31, h32]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: if the three sample values share the same stationary
cubic Taylor model around `αStar`, then the centered quadratic-interpolation step reduces to the
source-facing pairwise-error term with the common denominator canceled. -/
lemma quadraticInterpolationStepCentered_of_stationaryCubicModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 : φ a₁ = φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3)
    (hφ2 : φ a₂ = φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3)
    (hφ3 : φ a₃ = φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3) :
    2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) =
      -ρ * ((αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)) := by
  let Q : ℝ := (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)
  have hQ_ne : Q ≠ 0 := by
    -- Pairwise distinctness keeps the common interpolation denominator nonzero.
    dsimp [Q]
    exact
      mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
        (sub_ne_zero.mpr h23)
  have hscaled :
      (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) * Q =
        (-ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁))) * Q := by
    -- First reuse the centered-step common-denominator identity from `(2.4.30)` and `(2.4.31)`.
    calc
      (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) * Q =
          2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * Q *
            (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) := by
              ring
      _ =
          φ a₁ * (2 * αStar - (a₂ + a₃)) * (a₂ - a₃) +
            φ a₂ * (2 * αStar - (a₃ + a₁)) * (a₃ - a₁) +
            φ a₃ * (2 * αStar - (a₁ + a₂)) * (a₁ - a₂) := by
              simpa [Q] using
                quadraticInterpolationStep_centered_mul_commonDenominator h12 h13 h23 hdenom
      _ =
          (-ρ * ((αStar - a₁) * (αStar - a₂) +
              (αStar - a₂) * (αStar - a₃) +
              (αStar - a₃) * (αStar - a₁))) * Q := by
              -- The quadratic Taylor terms cancel, leaving exactly the pairwise cubic error term.
              rw [hφ1, hφ2, hφ3]
              dsimp [Q]
              ring
  -- Cancel the common interpolation denominator to expose the exact centered-step identity.
  exact mul_right_cancel₀ hQ_ne hscaled

/-- Helper for Chapter02 Theorem 2.4.3: at a stationary point, the derivative of the
interpolation error `φ - quadraticInterpolationInterpolant ...` is exactly the negated centered
step owner. This is the stable bridge from interpolant-derivative formulas back to the update
formula `(2.4.25)`. -/
lemma deriv_sub_quadraticInterpolationInterpolant_eq_neg_centeredStep
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ : ℝ}
    (h_smooth : ContDiff ℝ 1 φ)
    (h_stationary : deriv φ αStar = 0)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0) :
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
      -(2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) := by
  let D := quadraticInterpolationStepDenominator φ a₁ a₂ a₃
  let N := quadraticInterpolationStepNumerator φ a₁ a₂ a₃
  let C := φ a₁ - D * a₁ ^ 2 + N * a₁
  have hp_diff : DifferentiableAt ℝ (quadraticInterpolationInterpolant φ a₁ a₂ a₃) αStar := by
    have hpoly :
        quadraticInterpolationInterpolant φ a₁ a₂ a₃ =
          fun x : ℝ ↦ D * x ^ (2 : ℕ) - N * x + C := by
      -- Freeze the interpolant as an ordinary quadratic polynomial before differentiating it.
      funext x
      simp [quadraticInterpolationInterpolant, D, N, C]
    rw [hpoly]
    fun_prop
  have hderiv_sub :
      deriv (φ - quadraticInterpolationInterpolant φ a₁ a₂ a₃) αStar =
        deriv φ αStar - deriv (quadraticInterpolationInterpolant φ a₁ a₂ a₃) αStar := by
    -- Differentiate the interpolation error once so the stationary-point hypothesis applies.
    simpa using
      deriv_sub (h_smooth.contDiffAt.differentiableAt (by decide)) hp_diff
  -- Route correction: consume the explicit derivative owner once here, so later remainder lemmas
  -- can target `deriv (φ - quadraticInterpolationInterpolant ...) αStar` directly.
  change deriv (φ - quadraticInterpolationInterpolant φ a₁ a₂ a₃) αStar =
      -(2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        (αStar - quadraticInterpolationStep φ a₁ a₂ a₃))
  rw [hderiv_sub, h_stationary, deriv_quadraticInterpolationInterpolant]
  simp only [zero_sub, neg_sub]
  rw [quadraticInterpolationStep]
  field_simp [D, hdenom]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: under one shared stationary cubic sample model, the
derivative of the interpolation error at `αStar` is exactly the source pairwise-error sum. -/
lemma quadraticInterpolationInterpolantDerivError_of_stationaryCubicModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ : ℝ}
    (h_smooth : ContDiff ℝ 1 φ)
    (h_stationary : deriv φ αStar = 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 : φ a₁ = φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3)
    (hφ2 : φ a₂ = φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3)
    (hφ3 : φ a₃ = φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3) :
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
      ρ * ((αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)) := by
  -- Rewrite the interpolation-error derivative through the centered-step owner, then substitute
  -- the exact shared-cubic centered-step formula.
  calc
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
        -(2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) := by
            exact deriv_sub_quadraticInterpolationInterpolant_eq_neg_centeredStep
              h_smooth h_stationary hdenom
    _ =
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁)) := by
            rw [quadraticInterpolationStepCentered_of_stationaryCubicModel
              h12 h13 h23 hdenom hφ1 hφ2 hφ3]
            ring

namespace DerivError

/-- Helper for Chapter02 Theorem 2.4.3: splitting `φ` into its frozen stationary cubic Taylor
model plus the residual rewrites the interpolation-error derivative into the exact cubic lead
plus the residual interpolation error. This keeps the quartic remainder control separate from the
live denominator algebra. -/
lemma split_stationaryCubic
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ : ℝ}
    (h_smooth : ContDiff ℝ 1 φ)
    (_h_stationary : deriv φ αStar = 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (_hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hχdenom :
      quadraticInterpolationStepDenominator
          (fun x ↦ φ αStar + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ))
          a₁ a₂ a₃ ≠ 0) :
    let χ : ℝ → ℝ :=
      fun x ↦ φ αStar + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)
    let ψ : ℝ → ℝ := fun x ↦ φ x - χ x
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
      ρ * ((αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)) +
        deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := by
  dsimp
  let χ : ℝ → ℝ :=
    fun x ↦ φ αStar + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)
  let ψ : ℝ → ℝ := fun x ↦ φ x - χ x
  have hχ_smooth : ContDiff ℝ 1 χ := by
    -- The frozen stationary cubic Taylor model is a polynomial in `x`.
    dsimp [χ]
    fun_prop
  have hψ_smooth : ContDiff ℝ 1 ψ := by
    -- Subtracting the frozen cubic model keeps the residual differentiable.
    dsimp [ψ]
    exact h_smooth.sub hχ_smooth
  have hχ_err_diff :
      DifferentiableAt ℝ
        (fun x ↦ χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) αStar := by
    -- The cubic-model interpolation error is differentiable because both terms are polynomials.
    have hinterp_diff :
        DifferentiableAt ℝ (quadraticInterpolationInterpolant χ a₁ a₂ a₃) αStar := by
      dsimp [χ]
      fun_prop [quadraticInterpolationInterpolant]
    exact (hχ_smooth.contDiffAt.differentiableAt (by decide)).sub hinterp_diff
  have hψ_err_diff :
      DifferentiableAt ℝ
        (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := by
    -- The same holds for the residual interpolation error.
    have hinterp_diff :
        DifferentiableAt ℝ (quadraticInterpolationInterpolant ψ a₁ a₂ a₃) αStar := by
      dsimp [ψ]
      fun_prop [quadraticInterpolationInterpolant]
    exact (hψ_smooth.contDiffAt.differentiableAt (by decide)).sub hinterp_diff
  have hsplit_fun :
      (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) =
        fun x ↦
          (ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) +
            (χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) := by
    -- Use the linearity of the interpolant once to split the owner into residual and cubic parts.
    funext x
    calc
      φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x
          = (ψ x + χ x) -
              quadraticInterpolationInterpolant (fun y ↦ ψ y + χ y) a₁ a₂ a₃ x := by
                simp [ψ, χ]
      _ = (ψ x + χ x) -
            (quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x +
              quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) := by
              rw [quadraticInterpolationInterpolant_add]
      _ = (ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) +
            (χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) := by
              ring
  have hχ_stationary : deriv χ αStar = 0 := by
    -- The frozen cubic model is stationary at the Taylor center.
    simpa [χ] using deriv_stationaryCubicTaylorModel_at_center
  have hχ_lead :
      deriv (fun x ↦ χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) αStar =
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁)) := by
    -- The frozen Taylor model is exactly the stationary cubic owner handled by the existing API.
    have hχ_lead_raw :
        deriv (fun x ↦ χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) αStar =
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) :=
      @quadraticInterpolationInterpolantDerivError_of_stationaryCubicModel
        χ αStar a₁ a₂ a₃ A ρ
        hχ_smooth hχ_stationary h12 h13 h23 hχdenom
        (by simp [χ]) (by simp [χ]) (by simp [χ])
    simpa [χ] using hχ_lead_raw
  -- Differentiate the split owner, then replace the cubic contribution by its exact lead term.
  calc
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar
        = deriv
            (fun x ↦
              (ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) +
                (χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x))
            αStar := by
              rw [hsplit_fun]
    _ =
        deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar +
          deriv (fun x ↦ χ x - quadraticInterpolationInterpolant χ a₁ a₂ a₃ x) αStar := by
            exact deriv_add hψ_err_diff hχ_err_diff
    _ =
        deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar +
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) := by
              rw [hχ_lead]
    _ =
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁)) +
          deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := by
            ring

end DerivError

/-- Helper for Chapter02 Theorem 2.4.3: if the three sample values share the same stationary
quartic Taylor model around `αStar`, then the interpolation denominator is the quadratic
coefficient plus the expected cubic and quartic symmetric corrections. -/
lemma quadraticInterpolationStepDenominator_of_stationaryQuarticModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ * (a₃ - αStar) ^ 4) :
    quadraticInterpolationStepDenominator φ a₁ a₂ a₃ =
      A + ρ * ((a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar)) +
        σ * ((a₁ - αStar) ^ 2 + (a₁ - αStar) * (a₂ - αStar) + (a₁ - αStar) * (a₃ - αStar) +
          (a₂ - αStar) ^ 2 + (a₂ - αStar) * (a₃ - αStar) + (a₃ - αStar) ^ 2) := by
  have h21 : a₂ ≠ a₁ := h12.symm
  have h31 : a₃ ≠ a₁ := h13.symm
  have h32 : a₃ ≠ a₂ := h23.symm
  -- Route correction: once the quartic coefficient is genuinely shared, the denominator owner
  -- still has one exact symmetric normal form and no longer needs sample-wise defect transport.
  unfold quadraticInterpolationStepDenominator
  rw [hφ1, hφ2, hφ3]
  field_simp [h12, h13, h23, h21, h31, h32]
  ring

/-- Helper for Chapter02 Theorem 2.4.3: if the three sample values share the same stationary
quartic Taylor model around `αStar`, then the centered quadratic-interpolation step equals the
source cubic pair-sum term plus one exact quartic symmetric correction. -/
lemma quadraticInterpolationStepCentered_of_stationaryQuarticModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ * (a₃ - αStar) ^ 4) :
    2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
        (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) =
      -ρ * ((αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)) +
        σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
          (2 * αStar - (a₂ + a₃))) := by
  let Q : ℝ := (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)
  have hQ_ne : Q ≠ 0 := by
    -- Pairwise distinctness keeps the common interpolation denominator nonzero here as well.
    dsimp [Q]
    exact
      mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
        (sub_ne_zero.mpr h23)
  have hscaled :
      (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) * Q =
        (-ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) +
          σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
            (2 * αStar - (a₂ + a₃)))) * Q := by
    -- Reuse the stable centered-step owner, then expand one shared quartic model once.
    calc
      (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) * Q =
          2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * Q *
            (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) := by
              ring
      _ =
          φ a₁ * (2 * αStar - (a₂ + a₃)) * (a₂ - a₃) +
            φ a₂ * (2 * αStar - (a₃ + a₁)) * (a₃ - a₁) +
            φ a₃ * (2 * αStar - (a₁ + a₂)) * (a₁ - a₂) := by
              simpa [Q] using
                quadraticInterpolationStep_centered_mul_commonDenominator h12 h13 h23 hdenom
      _ =
          (-ρ * ((αStar - a₁) * (αStar - a₂) +
              (αStar - a₂) * (αStar - a₃) +
              (αStar - a₃) * (αStar - a₁)) +
            σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
              (2 * αStar - (a₂ + a₃)))) * Q := by
              -- The shared quartic model keeps the same cubic pair-sum core and contributes one
              -- extra symmetric cubic factor.
              rw [hφ1, hφ2, hφ3]
              dsimp [Q]
              ring_nf
  -- Cancel the same common denominator to recover the exact quartic normal form.
  exact mul_right_cancel₀ hQ_ne hscaled

/-- Helper for Chapter02 Theorem 2.4.3: under one shared stationary quartic sample model, the
derivative of the interpolation error at `αStar` is the source cubic pair-sum term plus one
exact quartic correction. -/
lemma quadraticInterpolationInterpolantDerivError_of_stationaryQuarticModel
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ : ℝ}
    (h_smooth : ContDiff ℝ 1 φ)
    (h_stationary : deriv φ αStar = 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ * (a₃ - αStar) ^ 4) :
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
      ρ * ((αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)) -
        σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
          (2 * αStar - (a₂ + a₃))) := by
  -- The quartic-model derivative formula is the same bridge, followed by the exact quartic
  -- centered-step identity.
  calc
    deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
        -(2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) := by
            exact deriv_sub_quadraticInterpolationInterpolant_eq_neg_centeredStep
              h_smooth h_stationary hdenom
    _ =
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁)) -
          σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
            (2 * αStar - (a₂ + a₃))) := by
            rw [quadraticInterpolationStepCentered_of_stationaryQuarticModel
              h12 h13 h23 hdenom hφ1 hφ2 hφ3]
            ring

/-- Helper for Chapter02 Theorem 2.4.3: the shared quartic correction term in the interpolation
error derivative is controlled by the cube of the largest local node error. -/
lemma quadraticInterpolationSharedQuarticCorrection_abs_le_eight_mul_maxCube
    {αStar a₁ a₂ a₃ : ℝ} :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |(2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) * (2 * αStar - (a₂ + a₃))|
      ≤ 8 * B ^ (3 : ℕ) := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  have hB_nonneg : 0 ≤ B := by
    -- The maximal local node error is nonnegative because it is a maximum of absolute values.
    dsimp [B]
    positivity
  have hB1 : |a₁ - αStar| ≤ B := by
    -- The first node error is one of the entries defining the block maximum.
    dsimp [B]
    exact le_max_left _ _
  have hB2 : |a₂ - αStar| ≤ B := by
    -- The second node error sits inside the right branch of the same block maximum.
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : |a₃ - αStar| ≤ B := by
    -- The third node error is the rightmost entry of the block maximum.
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h12 :
      |2 * αStar - (a₁ + a₂)| ≤ 2 * B := by
    -- Each symmetric sum is bounded by the sum of the two active node errors.
    calc
      |2 * αStar - (a₁ + a₂)| = |(αStar - a₁) + (αStar - a₂)| := by ring_nf
      _ ≤ |αStar - a₁| + |αStar - a₂| := abs_add_le _ _
      _ = |a₁ - αStar| + |a₂ - αStar| := by rw [abs_sub_comm (αStar) a₁, abs_sub_comm (αStar) a₂]
      _ ≤ B + B := by exact add_le_add hB1 hB2
      _ = 2 * B := by ring
  have h13 :
      |2 * αStar - (a₁ + a₃)| ≤ 2 * B := by
    -- The same bound holds for the other two symmetric sums.
    calc
      |2 * αStar - (a₁ + a₃)| = |(αStar - a₁) + (αStar - a₃)| := by ring_nf
      _ ≤ |αStar - a₁| + |αStar - a₃| := abs_add_le _ _
      _ = |a₁ - αStar| + |a₃ - αStar| := by rw [abs_sub_comm (αStar) a₁, abs_sub_comm (αStar) a₃]
      _ ≤ B + B := by exact add_le_add hB1 hB3
      _ = 2 * B := by ring
  have h23 :
      |2 * αStar - (a₂ + a₃)| ≤ 2 * B := by
    -- And likewise for the remaining pair.
    calc
      |2 * αStar - (a₂ + a₃)| = |(αStar - a₂) + (αStar - a₃)| := by ring_nf
      _ ≤ |αStar - a₂| + |αStar - a₃| := abs_add_le _ _
      _ = |a₂ - αStar| + |a₃ - αStar| := by rw [abs_sub_comm (αStar) a₂, abs_sub_comm (αStar) a₃]
      _ ≤ B + B := by exact add_le_add hB2 hB3
      _ = 2 * B := by ring
  -- Multiply the three one-factor bounds and simplify the resulting cube of `2 * B`.
  calc
    |(2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) * (2 * αStar - (a₂ + a₃))|
        = |2 * αStar - (a₁ + a₂)| * |2 * αStar - (a₁ + a₃)| * |2 * αStar - (a₂ + a₃)| := by
            rw [abs_mul, abs_mul]
    _ ≤ (2 * B) * (2 * B) * (2 * B) := by
          gcongr
    _ = 8 * B ^ (3 : ℕ) := by
          ring_nf

namespace DerivError

/-- Helper for Chapter02 Theorem 2.4.3: under one shared stationary quartic sample model, the
interpolation-error derivative differs from its cubic lead by at most a cubic basin factor. -/
lemma sub_cubicLead_abs_le_ofSharedQuartic
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ : ℝ}
    (h_smooth : ContDiff ℝ 1 φ)
    (h_stationary : deriv φ αStar = 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ * (a₃ - αStar) ^ 4) :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar -
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁))|
      ≤ (8 * |σ|) * B ^ (3 : ℕ) := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  have hEq :
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar -
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) =
        -σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
          (2 * αStar - (a₂ + a₃))) := by
    -- Reuse the exact quartic-model identity and move the cubic lead to the left-hand side.
    calc
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar -
            ρ * ((αStar - a₁) * (αStar - a₂) +
              (αStar - a₂) * (αStar - a₃) +
              (αStar - a₃) * (αStar - a₁))
          =
        (ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) -
          σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
            (2 * αStar - (a₂ + a₃)))) -
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) := by
              rw [quadraticInterpolationInterpolantDerivError_of_stationaryQuarticModel
                h_smooth h_stationary h12 h13 h23 hdenom hφ1 hφ2 hφ3]
      _ = -σ * ((2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) *
            (2 * αStar - (a₂ + a₃))) := by
              ring
  have hCorr :
      |(2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) * (2 * αStar - (a₂ + a₃))|
        ≤ 8 * B ^ (3 : ℕ) := by
    -- Bound the exact quartic correction by the cubic power of the largest local node error.
    simpa [B] using quadraticInterpolationSharedQuarticCorrection_abs_le_eight_mul_maxCube
  -- Take absolute values and apply the correction-term bound.
  rw [hEq, abs_mul, abs_neg]
  calc
    |σ| *
        |(2 * αStar - (a₁ + a₂)) * (2 * αStar - (a₁ + a₃)) * (2 * αStar - (a₂ + a₃))|
      ≤ |σ| * (8 * B ^ (3 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hCorr (abs_nonneg _)
    _ = (8 * |σ|) * B ^ (3 : ℕ) := by ring

end DerivError

namespace StepDenominator

/-- Helper for Chapter02 Theorem 2.4.3: with sample-wise quartic remainder coefficients
`σ₁`, `σ₂`, `σ₃`, the interpolation denominator differs from its shared-cubic normal form by one
exact common-denominator perturbation term at each sample point. -/
lemma sub_stationaryCubic_mul_commonDenominator
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ₁ σ₂ σ₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ₁ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ₂ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ₃ * (a₃ - αStar) ^ 4) :
    (quadraticInterpolationStepDenominator φ a₁ a₂ a₃ -
        (A + ρ * ((a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar)))) *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) =
      σ₁ * (a₁ - αStar) ^ 4 * (a₂ - a₃) +
        σ₂ * (a₂ - αStar) ^ 4 * (a₃ - a₁) +
        σ₃ * (a₃ - αStar) ^ 4 * (a₁ - a₂) := by
  have h21 : a₂ ≠ a₁ := h12.symm
  have h31 : a₃ ≠ a₁ := h13.symm
  have h32 : a₃ ≠ a₂ := h23.symm
  -- Route correction: keep the genuinely sample-wise quartic coefficients explicit and package
  -- them as one exact common-denominator perturbation, rather than forcing a fictitious shared
  -- quartic normal form.
  unfold quadraticInterpolationStepDenominator
  rw [hφ1, hφ2, hφ3]
  field_simp [h12, h13, h23, h21, h31, h32]
  ring

end StepDenominator

namespace StepCentered

/-- Helper for Chapter02 Theorem 2.4.3: with sample-wise quartic remainder coefficients
`σ₁`, `σ₂`, `σ₃`, the centered quadratic-interpolation step differs from the shared-cubic source
identity by one exact common-denominator quartic perturbation term for each sample value. -/
lemma add_stationaryCubic_mul_commonDenom
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ₁ σ₂ σ₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ₁ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ₂ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ₃ * (a₃ - αStar) ^ 4) :
    (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) +
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁))) *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) =
      σ₁ * (a₁ - αStar) ^ 4 * ((a₃ - αStar) ^ 2 - (a₂ - αStar) ^ 2) +
        σ₂ * (a₂ - αStar) ^ 4 * ((a₁ - αStar) ^ 2 - (a₃ - αStar) ^ 2) +
        σ₃ * (a₃ - αStar) ^ 4 * ((a₂ - αStar) ^ 2 - (a₁ - αStar) ^ 2) := by
  let Q : ℝ := (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)
  -- Reuse the exact centered-step owner, then move the shared-cubic source term to the left and
  -- collect the remaining sample-wise quartic perturbations.
  calc
    (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) +
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁))) * Q =
        2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ * Q *
            (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) +
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) * Q := by
          ring
    _ =
        (φ a₁ * (2 * αStar - (a₂ + a₃)) * (a₂ - a₃) +
          φ a₂ * (2 * αStar - (a₃ + a₁)) * (a₃ - a₁) +
          φ a₃ * (2 * αStar - (a₁ + a₂)) * (a₁ - a₂)) +
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) * Q := by
          rw [quadraticInterpolationStep_centered_mul_commonDenominator h12 h13 h23 hdenom]
    _ =
        σ₁ * (a₁ - αStar) ^ 4 * ((a₃ - αStar) ^ 2 - (a₂ - αStar) ^ 2) +
          σ₂ * (a₂ - αStar) ^ 4 * ((a₁ - αStar) ^ 2 - (a₃ - αStar) ^ 2) +
          σ₃ * (a₃ - αStar) ^ 4 * ((a₂ - αStar) ^ 2 - (a₁ - αStar) ^ 2) := by
          rw [hφ1, hφ2, hφ3]
          dsimp [Q]
          ring

end StepCentered

namespace DerivError

/-- Helper for Chapter02 Theorem 2.4.3: with sample-wise quartic coefficients `σ₁`, `σ₂`,
`σ₃`, the derivative of the interpolation error differs from the shared cubic lead by the exact
same quartic perturbation once the common node denominator is cleared. -/
lemma sub_stationaryCubicLead_mul_commonDenom
    {φ : ℝ → ℝ} {αStar a₁ a₂ a₃ A ρ σ₁ σ₂ σ₃ : ℝ}
    (h_smooth : ContDiff ℝ 1 φ)
    (h_stationary : deriv φ αStar = 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hdenom : quadraticInterpolationStepDenominator φ a₁ a₂ a₃ ≠ 0)
    (hφ1 :
      φ a₁ =
        φ αStar + A * (a₁ - αStar) ^ 2 + ρ * (a₁ - αStar) ^ 3 + σ₁ * (a₁ - αStar) ^ 4)
    (hφ2 :
      φ a₂ =
        φ αStar + A * (a₂ - αStar) ^ 2 + ρ * (a₂ - αStar) ^ 3 + σ₂ * (a₂ - αStar) ^ 4)
    (hφ3 :
      φ a₃ =
        φ αStar + A * (a₃ - αStar) ^ 2 + ρ * (a₃ - αStar) ^ 3 + σ₃ * (a₃ - αStar) ^ 4) :
    (deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar -
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁))) *
        ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) =
      -(σ₁ * (a₁ - αStar) ^ 4 * ((a₃ - αStar) ^ 2 - (a₂ - αStar) ^ 2) +
        σ₂ * (a₂ - αStar) ^ 4 * ((a₁ - αStar) ^ 2 - (a₃ - αStar) ^ 2) +
        σ₃ * (a₃ - αStar) ^ 4 * ((a₂ - αStar) ^ 2 - (a₁ - αStar) ^ 2)) := by
  let Q : ℝ := (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)
  have hderiv :
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
        -(2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
          (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) := by
    -- Rewrite the interpolation-error derivative through the centered-step owner first.
    exact deriv_sub_quadraticInterpolationInterpolant_eq_neg_centeredStep
      h_smooth h_stationary hdenom
  have hcentered :
      (2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
            (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) +
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁))) * Q =
        σ₁ * (a₁ - αStar) ^ 4 * ((a₃ - αStar) ^ 2 - (a₂ - αStar) ^ 2) +
          σ₂ * (a₂ - αStar) ^ 4 * ((a₁ - αStar) ^ 2 - (a₃ - αStar) ^ 2) +
          σ₃ * (a₃ - αStar) ^ 4 * ((a₂ - αStar) ^ 2 - (a₁ - αStar) ^ 2) := by
    -- Then reuse the exact cleared-denominator centered-step defect identity.
    simpa [Q] using
      StepCentered.add_stationaryCubic_mul_commonDenom h12 h13 h23 hdenom hφ1 hφ2 hφ3
  -- The derivative defect is just the negative of the centered-step defect after the same
  -- common-denominator clearing.
  calc
    (deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar -
        ρ * ((αStar - a₁) * (αStar - a₂) +
          (αStar - a₂) * (αStar - a₃) +
          (αStar - a₃) * (αStar - a₁))) * Q =
        (-(2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
            (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) -
          ρ * ((αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁))) * Q := by
          rw [hderiv]
    _ =
        -((2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ *
              (αStar - quadraticInterpolationStep φ a₁ a₂ a₃) +
            ρ * ((αStar - a₁) * (αStar - a₂) +
              (αStar - a₂) * (αStar - a₃) +
              (αStar - a₃) * (αStar - a₁))) * Q) := by
          ring
    _ =
        -(σ₁ * (a₁ - αStar) ^ 4 * ((a₃ - αStar) ^ 2 - (a₂ - αStar) ^ 2) +
          σ₂ * (a₂ - αStar) ^ 4 * ((a₁ - αStar) ^ 2 - (a₃ - αStar) ^ 2) +
          σ₃ * (a₃ - αStar) ^ 4 * ((a₂ - αStar) ^ 2 - (a₁ - αStar) ^ 2)) := by
          rw [hcentered]

end DerivError

/-- Helper for Chapter02 Theorem 2.4.3: whenever the next iterate is already `αStar`, the
textbook `Q`-error ratio at the current index vanishes. -/
lemma qErrorRatio_eq_zero_of_next_eq
    {α : ℕ → ℝ} {αStar p : ℝ} {k : ℕ}
    (hnext : α (k + 1) = αStar) :
    qErrorRatio α αStar p k = 0 := by
  -- The numerator norm is zero, so the totalized quotient is exactly zero.
  rw [qErrorRatio_apply, hnext, sub_self, norm_zero, zero_div]

/-- Helper for Chapter02 Theorem 2.4.3: if a tail of the sequence is literally constant at
`αStar`, then the whole sequence converges to `αStar`. -/
lemma tendsto_of_eventuallyEq_const
    {α : ℕ → ℝ} {αStar : ℝ}
    (hα : α =ᶠ[atTop] fun _ ↦ αStar) :
    Tendsto α atTop (nhds αStar) := by
  -- Eventual equality with the constant tail transfers convergence immediately.
  exact Tendsto.congr' hα.symm tendsto_const_nhds

/-- Helper for Chapter02 Theorem 2.4.3: if every sufficiently late next iterate already equals
`αStar`, then the textbook `Q`-error ratio tail is identically zero. -/
lemma tendsto_qErrorRatio_zero_of_eventually_next_eq
    {α : ℕ → ℝ} {αStar p : ℝ}
    (hnext : ∀ᶠ k in atTop, α (k + 1) = αStar) :
    Tendsto (qErrorRatio α αStar p) atTop (nhds 0) := by
  have hratio :
      qErrorRatio α αStar p =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    -- Each tail numerator vanishes as soon as the corresponding next iterate is stationary.
    filter_upwards [hnext] with k hk
    exact qErrorRatio_eq_zero_of_next_eq hk
  -- Eventual equality with the zero tail gives the desired quotient limit.
  exact Tendsto.congr' hratio.symm tendsto_const_nhds

/-- Helper for Chapter02 Theorem 2.4.3: if every sufficiently late next iterate already equals
`αStar`, then the sequence itself is eventually constant at `αStar`. -/
lemma eventuallyEq_const_of_eventually_next_eq
    {α : ℕ → ℝ} {αStar : ℝ}
    (hnext : ∀ᶠ k in atTop, α (k + 1) = αStar) :
    α =ᶠ[atTop] fun _ ↦ αStar := by
  rcases Filter.eventually_atTop.1 hnext with ⟨N, hN⟩
  -- Shift the tail index forward once so the sequence values themselves are stationary.
  refine Filter.eventually_atTop.2 ⟨N + 1, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hN (N + m) (Nat.le_add_right N m)

/-- Helper for Chapter02 Theorem 2.4.3: an eventually constant tail at `αStar` forces every
textbook `R`-rate to be exactly `0`. -/
lemma rRate_eq_zero_of_eventuallyEq_const
    {α : ℕ → ℝ} {αStar : ℝ} (p : RRateOrder)
    (hconst : α =ᶠ[atTop] fun _ ↦ αStar) :
    R[p] α αStar = 0 := by
  rw [rRate_eq_limsup]
  have hroot :
      (fun k : ℕ ↦ Real.rpow (‖α k - αStar‖) (rRateExponent p k)) =ᶠ[atTop]
        fun _ : ℕ ↦ (0 : ℝ) := by
    -- On the constant tail, the root-error sequence is literally zero termwise.
    filter_upwards [hconst] with k hk
    have hkExp_ne : rRateExponent p k ≠ 0 := by
      rw [rRateExponent_eq]
      split_ifs with hp
      · have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        simpa [one_div] using inv_ne_zero hk_ne
      · have hp_pos : 0 < (p : ℝ) := by
          rcases RRateOrder.eq_one_or_one_lt p with hp1 | hp1
          · rw [hp1]
            norm_num
          · linarith
        have hp_ne : ((p : ℝ) ^ (k + 1 : ℕ)) ≠ 0 := by
          exact pow_ne_zero _ hp_pos.ne'
        simpa [one_div] using inv_ne_zero hp_ne
    rw [hk, sub_self, norm_zero]
    simp [Real.zero_rpow, hkExp_ne]
  -- Replace the limsup sequence by its eventually equal zero tail.
  simpa using Filter.limsup_congr hroot

/-- Helper for Chapter02 Theorem 2.4.3: once a higher-order `R` parameter `p > 1` sees an
eventual one-step contraction `|α (k + 1) - αStar| ≤ |α k - αStar|^p`, the corresponding
textbook `R[p]` rate is already strictly below `1`. This separates the final `R`-rate estimate
from the harder task of deriving the actual contractive step from the interpolation recurrence. -/
lemma rRate_lt_one_of_eventually_rpowContractive
    {α : ℕ → ℝ} {αStar p : ℝ}
    (hp_one : 1 < p)
    (hα : Tendsto α atTop (nhds αStar))
    (hcontract :
      ∀ᶠ k in atTop,
        |α (k + 1) - αStar| ≤ Real.rpow |α k - αStar| p) :
    R[RRateOrder.ofGtOne p hp_one] α αStar < 1 := by
  let pR : RRateOrder := RRateOrder.ofGtOne p hp_one
  let root : ℕ → ℝ := fun k ↦ Real.rpow (‖α k - αStar‖) (rRateExponent pR k)
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_one
  have hpR_eq : (pR : ℝ) = p := rfl
  have hpR_ne_one : (pR : ℝ) ≠ 1 := by
    dsimp [pR, RRateOrder.ofGtOne]
    exact hp_one.ne'
  have herror_tendsto : Tendsto (fun k : ℕ ↦ ‖α k - αStar‖) atTop (nhds 0) := by
    -- Reinterpret convergence to `αStar` as convergence of the norm-error sequence to `0`.
    rw [tendsto_iff_norm_sub_tendsto_zero] at hα
    exact hα
  rcases Metric.tendsto_atTop.1 herror_tendsto 1 zero_lt_one with ⟨N₀, hN₀⟩
  rcases Filter.eventually_atTop.1 hcontract with ⟨N₁, hN₁⟩
  let N : ℕ := max N₀ N₁
  have hroot_step :
      ∀ n : ℕ, N ≤ n → root (n + 1) ≤ root n := by
    intro n hn
    have hstep :
        ‖α (n + 1) - αStar‖ ≤ Real.rpow ‖α n - αStar‖ p := by
      simpa [Real.norm_eq_abs] using hN₁ n (le_trans (le_max_right _ _) hn)
    have hExp_nonneg : 0 ≤ rRateExponent pR (n + 1) := rRateExponent_nonneg pR (n + 1)
    have hExp_eq :
        p * rRateExponent pR (n + 1) = rRateExponent pR n := by
      -- The higher-order `R` exponent shifts exactly by one factor of `p`.
      calc
        p * rRateExponent pR (n + 1) = p * (((pR : ℝ) ^ (n + 2 : ℕ))⁻¹) := by
              rw [rRateExponent_eq, if_neg hpR_ne_one]
              simp [one_div]
        _ = p * (p ^ (n + 2 : ℕ))⁻¹ := by
              rw [hpR_eq]
        _ = 1 / p ^ (n + 1 : ℕ) := by
              rw [pow_succ']
              field_simp [pow_ne_zero _ hp_pos.ne']
        _ = ((pR : ℝ) ^ (n + 1 : ℕ))⁻¹ := by
              rw [hpR_eq]
              simp [one_div]
        _ = rRateExponent pR n := by
              rw [rRateExponent_eq, if_neg hpR_ne_one]
              simp [one_div]
    -- Raise the contractive step to the positive `R` exponent and normalize the exponent.
    calc
      root (n + 1)
          = Real.rpow ‖α (n + 1) - αStar‖ (rRateExponent pR (n + 1)) := by
              rfl
      _ ≤ Real.rpow (Real.rpow ‖α n - αStar‖ p) (rRateExponent pR (n + 1)) := by
            exact Real.rpow_le_rpow (norm_nonneg _) hstep hExp_nonneg
      _ = Real.rpow ‖α n - αStar‖ (p * rRateExponent pR (n + 1)) := by
            symm
            exact Real.rpow_mul (norm_nonneg _) p (rRateExponent pR (n + 1))
      _ = root n := by
            simp [root, hExp_eq]
  have hroot_tail_bound : ∀ m : ℕ, root (N + m) ≤ root N := by
    intro m
    induction m with
    | zero =>
        simp
    | succ m hm =>
        -- Iterate the one-step monotonicity along the stabilized contractive tail.
        calc
          root (N + (m + 1)) = root (N + m + 1) := by simp [Nat.add_assoc]
          _ ≤ root (N + m) := hroot_step (N + m) (Nat.le_add_right N m)
          _ ≤ root N := hm
  have hroot_tail_event :
      ∀ᶠ n in atTop, root n ≤ root N := by
    -- Package the tail induction as an eventual limsup bound.
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hroot_tail_bound m
  have hrootN_lt_one : root N < 1 := by
    have hbase_lt_one : ‖α N - αStar‖ < 1 := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ N (le_max_left _ _)
    have hExp_pos : 0 < rRateExponent pR N := by
      rw [rRateExponent_eq, if_neg hpR_ne_one]
      positivity
    -- The stabilized tail starts strictly inside the unit ball, so the frozen root bound is `< 1`.
    exact Real.rpow_lt_one (norm_nonneg _) hbase_lt_one hExp_pos
  have hCobounded :
      Filter.IsCoboundedUnder (fun a b : ℝ ↦ a ≤ b) atTop root := by
    change
      ∃ b : ℝ,
        ∀ a : ℝ, (∀ᶠ n in atTop, root n ≤ a) → b ≤ a
    refine ⟨0, ?_⟩
    intro a ha
    rcases ha.exists with ⟨n, hn⟩
    exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
  have hBounded :
      Filter.IsBoundedUnder (fun a b : ℝ ↦ a ≤ b) atTop root := ⟨root N, hroot_tail_event⟩
  have hRateLe : R[pR] α αStar ≤ root N := by
    -- The eventual root bound transfers directly to the textbook limsup definition of `R[p]`.
    rw [rRate_eq_limsup]
    refine (limsup_le_iff hCobounded hBounded).2 ?_
    intro y hy
    filter_upwards [hroot_tail_event] with n hn
    exact lt_of_le_of_lt hn hy
  exact lt_of_le_of_lt hRateLe hrootN_lt_one

/-- Helper for Chapter02 Theorem 2.4.3: an eventual order-`p` estimate with a positive constant
still forces `R[p] < 1`. The proof rescales the error sequence by a fixed factor so the constant
disappears and the contractive Chapter 1 owner applies directly. -/
lemma rRate_lt_one_of_eventually_cRpowEstimate
    {α : ℕ → ℝ} {αStar p C : ℝ}
    (hp_one : 1 < p)
    (hC_pos : 0 < C)
    (hα : Tendsto α atTop (nhds αStar))
    (hEstimate :
      ∀ᶠ k in atTop,
        |α (k + 1) - αStar| ≤ C * Real.rpow |α k - αStar| p) :
    R[RRateOrder.ofGtOne p hp_one] α αStar < 1 := by
  let D : ℝ := max C 1
  let T : ℝ := Real.rpow D (1 / (p - 1))
  let q : ℕ → ℝ := fun k ↦ T * |α k - αStar|
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp_one
  have hD_pos : 0 < D := by
    -- The enlarged constant is positive because it dominates `1`.
    dsimp [D]
    positivity
  have hD_ge_C : C ≤ D := by
    -- Replacing `C` by `D = max C 1` preserves the tail estimate.
    dsimp [D]
    exact le_max_left _ _
  have hD_ge_one : 1 ≤ D := by
    -- The same enlargement also guarantees a scaling factor at least `1`.
    dsimp [D]
    exact le_max_right _ _
  have hT_nonneg : 0 ≤ T := by
    -- The scaling factor is a positive `rpow` of the positive constant `D`.
    exact (Real.rpow_pos_of_pos hD_pos _).le
  have hT_ge_one : 1 ≤ T := by
    -- Because `D ≥ 1` and the exponent is positive, the scaling does not shrink errors.
    calc
      1 = Real.rpow (1 : ℝ) (1 / (p - 1)) := by simp
      _ ≤ Real.rpow D (1 / (p - 1)) := by
            exact Real.rpow_le_rpow (by norm_num) hD_ge_one (by positivity)
      _ = T := by rfl
  have herror_tendsto : Tendsto (fun k : ℕ ↦ |α k - αStar|) atTop (nhds 0) := by
    -- Convert convergence to `αStar` into convergence of the scalar absolute error.
    have hsub_tendsto :
        Tendsto (fun k : ℕ ↦ α k - αStar) atTop (nhds (αStar - αStar)) := by
      exact hα.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ αStar) atTop (nhds αStar))
    simpa using hsub_tendsto.abs
  have hq_tendsto : Tendsto q atTop (nhds 0) := by
    -- The scaled absolute-error sequence still tends to zero.
    simpa [q] using (tendsto_const_nhds.mul herror_tendsto)
  have hEstimateD :
      ∀ᶠ k in atTop,
        |α (k + 1) - αStar| ≤ D * Real.rpow |α k - αStar| p := by
    -- Enlarge the original constant once so the later scaling factor is at least `1`.
    filter_upwards [hEstimate] with k hk
    exact le_trans hk <|
      mul_le_mul_of_nonneg_right hD_ge_C (Real.rpow_nonneg (abs_nonneg _) p)
  have hTpow : Real.rpow T p = D * T := by
    -- The chosen scaling exponent makes the constant disappear after one `p`-power.
    have hp_expr : (1 / (p - 1)) * p = 1 + 1 / (p - 1) := by
      field_simp [hp_sub_pos.ne']
      ring
    calc
      Real.rpow T p
          = Real.rpow (Real.rpow D (1 / (p - 1))) p := by rfl
      _ = Real.rpow D ((1 / (p - 1)) * p) := by
            exact (Real.rpow_mul hD_pos.le (1 / (p - 1)) p).symm
      _ = Real.rpow D (1 + 1 / (p - 1)) := by rw [hp_expr]
      _ = Real.rpow D 1 * Real.rpow D (1 / (p - 1)) := by
            exact Real.rpow_add hD_pos 1 (1 / (p - 1))
      _ = D * T := by
            simp [T]
  have hq_contract :
      ∀ᶠ k in atTop, |q (k + 1) - 0| ≤ Real.rpow |q k - 0| p := by
    -- Route correction: rescale by `T = D^(1/(p-1))`, so the factor `D` is absorbed into the
    -- exact identity `T^p = D * T`.
    filter_upwards [hEstimateD] with k hk
    calc
      |q (k + 1) - 0|
          = T * |α (k + 1) - αStar| := by
              simp [q, abs_of_nonneg hT_nonneg]
      _ ≤ T * (D * Real.rpow |α k - αStar| p) := by
            gcongr
      _ = Real.rpow T p * Real.rpow |α k - αStar| p := by
            rw [hTpow]
            ring
      _ = Real.rpow (T * |α k - αStar|) p := by
            exact (Real.mul_rpow hT_nonneg (abs_nonneg _)).symm
      _ = Real.rpow |q k - 0| p := by
            simp [q, abs_of_nonneg hT_nonneg]
  have hqRate :
      R[RRateOrder.ofGtOne p hp_one] q 0 < 1 := by
    -- The rescaled error sequence now satisfies the constant-free contractive hypothesis.
    exact rRate_lt_one_of_eventually_rpowContractive hp_one hq_tendsto hq_contract
  have hqMajorant : IsNonnegErrorMajorant α αStar q := by
    constructor
    · -- The majorant is nonnegative because it is a nonnegative multiple of an absolute value.
      intro k
      exact mul_nonneg hT_nonneg (abs_nonneg _)
    · -- The scaling factor `T ≥ 1` makes the rescaled absolute error dominate the original norm.
      intro k
      calc
        ‖α k - αStar‖ = |α k - αStar| := by rw [Real.norm_eq_abs]
        _ ≤ T * |α k - αStar| := by
              nlinarith [abs_nonneg (α k - αStar), hT_ge_one]
        _ = q k := by
              simp [q]
  have hRateLe :
      R[RRateOrder.ofGtOne p hp_one] α αStar ≤
        R[RRateOrder.ofGtOne p hp_one] q 0 := by
    -- Compare the original error sequence with the rescaled nonnegative majorant.
    exact rRate_le_of_isNonnegErrorMajorant hqMajorant hq_tendsto
  exact lt_of_le_of_lt hRateLe hqRate

/-- Helper for Chapter02 Theorem 2.4.3: denominator-safe `Q`-ratio convergence already yields an
eventual order-`p` one-step error estimate with a positive constant. This is the Chapter 1 bridge
needed once the quadratic-interpolation proof has produced a genuine no-hit tail. -/
theorem HasQRatioConvergenceTo.hasEventualRpowErrorEstimateTo
    {x : ℕ → ℝ} {xStar α β : ℝ}
    (h : HasQRatioConvergenceTo x xStar α β) :
    ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ᶠ k in atTop, |x (k + 1) - xStar| ≤ C * Real.rpow |x k - xStar| α := by
  refine ⟨|β| + 1, ?_, ?_⟩
  · -- The generic tail majorant uses the strictly positive constant `|β| + 1`.
    simpa [Set.mem_Ioi] using (show 0 < |β| + 1 by positivity)
  have hUpper : β < |β| + 1 := by
    calc
      β ≤ |β| := le_abs_self β
      _ < |β| + 1 := by linarith
  filter_upwards
      [h.ratio_tendsto.eventually (Iio_mem_nhds hUpper), h.eventually_ne] with k hkRatio hkNe
  have hnorm_pos : 0 < |x k - xStar| := by
    exact abs_pos.mpr (sub_ne_zero.mpr hkNe)
  have hdenom_pos : 0 < Real.rpow |x k - xStar| α := Real.rpow_pos_of_pos hnorm_pos α
  have hkRatio_le : qErrorRatio x xStar α k ≤ |β| + 1 := hkRatio.le
  -- Clear the positive denominator once and rewrite the real norms to absolute values.
  rw [qErrorRatio_apply, Real.norm_eq_abs, Real.norm_eq_abs] at hkRatio_le
  exact (div_le_iff₀ hdenom_pos).1 hkRatio_le

/-- Helper for Chapter02 Theorem 2.4.3: once an order-`p` `Q`-ratio limit is denominator-safe on
the tail, the existing Chapter 1 `R`-rate bridge already closes the strict `R[p] < 1`
conclusion. -/
lemma rRate_lt_one_of_hasQRatioConvergenceTo
    {α : ℕ → ℝ} {αStar p β : ℝ}
    (hp_one : 1 < p)
    (hq : HasQRatioConvergenceTo α αStar p β) :
    R[RRateOrder.ofGtOne p hp_one] α αStar < 1 := by
  rcases hq.hasEventualRpowErrorEstimateTo with ⟨C, hC_pos, hEstimate⟩
  -- Route correction: after packaging denominator safety, the remaining `R`-rate step is just
  -- the existing rescaling owner `rRate_lt_one_of_eventually_cRpowEstimate`.
  exact rRate_lt_one_of_eventually_cRpowEstimate hp_one hC_pos hq.tendsto hEstimate

/-- Helper for Chapter02 Theorem 2.4.3: an eventual no-hit tail upgrades an ordinary `Q`-ratio
limit to the denominator-safe Chapter 1 owner `HasQRatioConvergenceTo`. -/
lemma hasQRatioConvergenceTo_of_tendsto_of_eventualNoHitTail
    {α : ℕ → ℝ} {αStar p β : ℝ}
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hNoHitTail : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → α (k + 2) ≠ αStar)
    (hRatio_tendsto : Tendsto (qErrorRatio α αStar p) atTop (nhds β)) :
    HasQRatioConvergenceTo α αStar p β := by
  rcases hNoHitTail with ⟨N, hN⟩
  refine
    { tendsto := hα_tendsto
      eventually_ne := ?_
      ratio_tendsto := hRatio_tendsto }
  -- Shift the no-hit tail by two indices so the Chapter 1 denominator is nonzero eventually.
  refine Filter.eventually_atTop.2 ⟨N + 2, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    hN (N + m) (Nat.le_add_right N m)

/-- Helper for Chapter02 Theorem 2.4.3: an order-`q` one-step error estimate with `p < q`
controls the textbook `Q`-ratio of order `p` by the smaller power `q - p` of the current error. -/
lemma qErrorRatio_le_of_rpowErrorEstimate
    {α : ℕ → ℝ} {αStar p q C : ℝ} {k : ℕ}
    (hp_pos : 0 < p)
    (hpq : p < q)
    (hkEstimate :
      |α (k + 1) - αStar| ≤ C * Real.rpow |α k - αStar| q) :
    qErrorRatio α αStar p k ≤ C * Real.rpow |α k - αStar| (q - p) := by
  by_cases hkZero : α k = αStar
  · have hq_pos : 0 < q := lt_trans hp_pos hpq
    have hpow_q_zero : Real.rpow |α k - αStar| q = 0 := by
      rw [hkZero, sub_self, abs_zero]
      exact Real.zero_rpow hq_pos.ne'
    have hnum_zero : |α (k + 1) - αStar| = 0 := by
      have hle_zero : |α (k + 1) - αStar| ≤ 0 := by
        calc
          |α (k + 1) - αStar| ≤ C * Real.rpow |α k - αStar| q := hkEstimate
          _ = 0 := by rw [hpow_q_zero, mul_zero]
      exact le_antisymm hle_zero (abs_nonneg _)
    have hqp_ne : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
    have hratio_zero : qErrorRatio α αStar p k = 0 := by
      rw [qErrorRatio_apply]
      simp [Real.norm_eq_abs, hkZero, hnum_zero, hp_pos.ne']
    have hpow_qp_zero : Real.rpow |α k - αStar| (q - p) = 0 := by
      rw [hkZero, sub_self, abs_zero]
      exact Real.zero_rpow hqp_ne
    -- On a zero denominator the totalized quotient is still zero because the same estimate
    -- forces the next error to vanish.
    rw [hratio_zero, hpow_qp_zero]
    simp
  · have hkAbs_pos : 0 < |α k - αStar| := by
      exact abs_pos.mpr (sub_ne_zero.mpr (by simpa [eq_comm] using hkZero))
    have hpow_pos : 0 < Real.rpow |α k - αStar| p := Real.rpow_pos_of_pos hkAbs_pos p
    have hrpow_split :
        Real.rpow |α k - αStar| q =
          Real.rpow |α k - αStar| p * Real.rpow |α k - αStar| (q - p) := by
      calc
        Real.rpow |α k - αStar| q = Real.rpow |α k - αStar| (p + (q - p)) := by
          congr 2
          ring
        _ =
            Real.rpow |α k - αStar| p * Real.rpow |α k - αStar| (q - p) := by
              simpa using (Real.rpow_add hkAbs_pos p (q - p))
    -- Clear the positive denominator and split the stronger `q`-power into `p + (q - p)`.
    rw [qErrorRatio_apply]
    simp only [Real.norm_eq_abs]
    exact (div_le_iff₀ hpow_pos).2 <|
      calc
        |α (k + 1) - αStar| ≤ C * Real.rpow |α k - αStar| q := hkEstimate
        _ = C * (Real.rpow |α k - αStar| p * Real.rpow |α k - αStar| (q - p)) := by
              rw [hrpow_split]
        _ = (C * Real.rpow |α k - αStar| (q - p)) * Real.rpow |α k - αStar| p := by
              ring

/-- Helper for Chapter02 Theorem 2.4.3: once a sequence converges to `αStar` and satisfies an
eventual one-step estimate of order `q > p`, its textbook `Q`-error ratio of order `p` tends to
`0`. This is the scalar tail owner that will later consume a quadratic majorant with
`p = quadraticInterpolationOrder < 2`. -/
lemma tendsto_qErrorRatio_zero_of_eventually_rpowErrorEstimate
    {α : ℕ → ℝ} {αStar p q C : ℝ}
    (hp_pos : 0 < p)
    (hpq : p < q)
    (hα : Tendsto α atTop (nhds αStar))
    (hEstimate :
      ∀ᶠ k in atTop,
        |α (k + 1) - αStar| ≤ C * Real.rpow |α k - αStar| q) :
    Tendsto (qErrorRatio α αStar p) atTop (nhds 0) := by
  have herror_tendsto : Tendsto (fun k : ℕ ↦ |α k - αStar|) atTop (nhds 0) := by
    -- Convergence to `αStar` is equivalent to the absolute error tending to zero on `ℝ`.
    have hsub_tendsto :
        Tendsto (fun k : ℕ ↦ α k - αStar) atTop (nhds (αStar - αStar)) := by
      exact hα.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ αStar) atTop (nhds αStar))
    simpa using hsub_tendsto.norm
  have hpow_tendsto :
      Tendsto (fun k : ℕ ↦ Real.rpow |α k - αStar| (q - p)) atTop (nhds 0) := by
    -- The power exponent `q - p` is positive, so the vanishing base error keeps vanishing.
    exact Filter.Tendsto.rpow_const_nhds_zero herror_tendsto (sub_pos.mpr hpq)
  have hmajor_tendsto :
      Tendsto (fun k : ℕ ↦ C * Real.rpow |α k - αStar| (q - p)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hpow_tendsto)
  have hratio_nonneg : ∀ᶠ k in atTop, 0 ≤ qErrorRatio α αStar p k := by
    exact Eventually.of_forall fun k ↦ by
      rw [qErrorRatio_apply]
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hratio_le :
      ∀ᶠ k in atTop,
        qErrorRatio α αStar p k ≤ C * Real.rpow |α k - αStar| (q - p) := by
    filter_upwards [hEstimate] with k hk
    exact qErrorRatio_le_of_rpowErrorEstimate hp_pos hpq hk
  -- Squeeze the ratio sequence between `0` and the vanishing power majorant.
  exact squeeze_zero' hratio_nonneg hratio_le hmajor_tendsto

/-- Helper for Chapter02 Theorem 2.4.3: the cubic pair-sum term from the source recurrence is
controlled by three times the square of the largest local node error. -/
lemma quadraticInterpolationPairwiseSum_abs_le_three_mul_maxSq
    {αStar a₁ a₂ a₃ : ℝ} :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |(αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)| ≤
      3 * B ^ (2 : ℕ) := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  have hB_nonneg : 0 ≤ B := by
    -- The block maximum of three absolute errors is nonnegative.
    dsimp [B]
    positivity
  have hB1 : |a₁ - αStar| ≤ B := by
    -- Each node error is bounded by the defining block maximum.
    dsimp [B]
    exact le_max_left _ _
  have hB2 : |a₂ - αStar| ≤ B := by
    -- The middle node error sits in the right branch of the same maximum.
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : |a₃ - αStar| ≤ B := by
    -- The right node error is the final entry of the same maximum.
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have h12 :
      |(αStar - a₁) * (αStar - a₂)| ≤ B * B := by
    -- Bound the first product by multiplying the two one-factor block bounds.
    calc
      |(αStar - a₁) * (αStar - a₂)| = |a₁ - αStar| * |a₂ - αStar| := by
          rw [abs_mul, abs_sub_comm (αStar) a₁, abs_sub_comm (αStar) a₂]
      _ ≤ B * B := by
          exact mul_le_mul hB1 hB2 (abs_nonneg _) hB_nonneg
  have h23 :
      |(αStar - a₂) * (αStar - a₃)| ≤ B * B := by
    -- The same product bound holds for the second adjacent pair.
    calc
      |(αStar - a₂) * (αStar - a₃)| = |a₂ - αStar| * |a₃ - αStar| := by
          rw [abs_mul, abs_sub_comm (αStar) a₂, abs_sub_comm (αStar) a₃]
      _ ≤ B * B := by
          exact mul_le_mul hB2 hB3 (abs_nonneg _) hB_nonneg
  have h31 :
      |(αStar - a₃) * (αStar - a₁)| ≤ B * B := by
    -- And likewise for the remaining pair.
    calc
      |(αStar - a₃) * (αStar - a₁)| = |a₃ - αStar| * |a₁ - αStar| := by
          rw [abs_mul, abs_sub_comm (αStar) a₃, abs_sub_comm (αStar) a₁]
      _ ≤ B * B := by
          exact mul_le_mul hB3 hB1 (abs_nonneg _) hB_nonneg
  -- Sum the three product bounds and simplify the resulting coefficient.
  calc
    |(αStar - a₁) * (αStar - a₂) +
        (αStar - a₂) * (αStar - a₃) +
        (αStar - a₃) * (αStar - a₁)|
      ≤ |(αStar - a₁) * (αStar - a₂)| +
          |(αStar - a₂) * (αStar - a₃)| +
          |(αStar - a₃) * (αStar - a₁)| := by
            calc
              |(αStar - a₁) * (αStar - a₂) +
                  (αStar - a₂) * (αStar - a₃) +
                  (αStar - a₃) * (αStar - a₁)|
                ≤ |(αStar - a₁) * (αStar - a₂) + (αStar - a₂) * (αStar - a₃)| +
                    |(αStar - a₃) * (αStar - a₁)| := abs_add_le _ _
              _ ≤ |(αStar - a₁) * (αStar - a₂)| +
                    |(αStar - a₂) * (αStar - a₃)| +
                    |(αStar - a₃) * (αStar - a₁)| := by
                      gcongr
                      exact abs_add_le _ _
    _ ≤ B * B + (B * B + B * B) := by linarith
    _ = 3 * B ^ (2 : ℕ) := by
          ring_nf

namespace StepDenominator

/-- Helper for Chapter02 Theorem 2.4.3: inside the local derivative-control basin, the live
quadratic-interpolation denominator differs from the stationary quadratic coefficient
`iteratedDeriv 2 φ αStar / 2` by at most `M3` times the current three-point block radius. -/
lemma sub_stationaryQuadraticCoeff_abs_le
    {φ : ℝ → ℝ} {αStar δ m M3 M4 a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 4 φ)
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4)
    (ha₁ : |a₁ - αStar| < δ)
    (ha₂ : |a₂ - αStar| < δ)
    (ha₃ : |a₃ - αStar| < δ) :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |quadraticInterpolationStepDenominator φ a₁ a₂ a₃ - iteratedDeriv 2 φ αStar / 2|
      ≤ M3 * B := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg (a₁ - αStar)) ha₁
  have hB_nonneg : 0 ≤ B := by
    -- The block radius is nonnegative because it is a maximum of absolute values.
    dsimp [B]
    positivity
  have ha₁B : |a₁ - αStar| ≤ B := by
    -- Each node error is bounded by the shared block radius.
    dsimp [B]
    exact le_max_left _ _
  have ha₂B : |a₂ - αStar| ≤ B := by
    -- The middle node sits in the right branch of the same maximum.
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have ha₃B : |a₃ - αStar| ≤ B := by
    -- The right node is the last entry of the same block radius.
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hαStar_mem : αStar ∈ Set.Icc (αStar - δ) (αStar + δ) := by
    -- The center point belongs to the symmetric derivative-control interval.
    constructor <;> linarith
  have hM3_nonneg : 0 ≤ M3 := by
    -- A local absolute-value bound forces the third-derivative majorant to be nonnegative.
    exact le_trans (abs_nonneg _) (hLocalBounds αStar hαStar_mem).2.1
  rcases eq_halfIteratedDerivTwo_atHull h12 h13 h23 (h_smooth.of_le (by norm_num)) with
    ⟨ξ, hξ, hDξ⟩
  let lower : ℝ := min a₁ (min a₂ a₃)
  let upper : ℝ := max a₁ (max a₂ a₃)
  have hLowerUpper : lower ≤ upper := by
    -- The three-point convex hull is nonempty.
    dsimp [lower, upper]
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  have hξIcc : ξ ∈ Set.Icc lower upper := by
    -- Convert the unordered convex-hull witness to an ordered interval witness.
    simpa [Set.uIcc, lower, upper, min_eq_left hLowerUpper, max_eq_right hLowerUpper] using hξ
  have hLowerB : αStar - B ≤ lower := by
    -- Every sample point lies in the block interval, so the left hull endpoint does too.
    dsimp [lower]
    have ha₁Lower : αStar - B ≤ a₁ := by
      have ha₁Bounds : -B ≤ a₁ - αStar := (abs_le.mp ha₁B).1
      linarith
    have ha₂Lower : αStar - B ≤ a₂ := by
      have ha₂Bounds : -B ≤ a₂ - αStar := (abs_le.mp ha₂B).1
      linarith
    have ha₃Lower : αStar - B ≤ a₃ := by
      have ha₃Bounds : -B ≤ a₃ - αStar := (abs_le.mp ha₃B).1
      linarith
    exact le_min ha₁Lower (le_min ha₂Lower ha₃Lower)
  have hUpperB : upper ≤ αStar + B := by
    -- The same interval contains the right hull endpoint.
    dsimp [upper]
    have ha₁Upper : a₁ ≤ αStar + B := by
      have ha₁Bounds : a₁ - αStar ≤ B := (abs_le.mp ha₁B).2
      linarith
    have ha₂Upper : a₂ ≤ αStar + B := by
      have ha₂Bounds : a₂ - αStar ≤ B := (abs_le.mp ha₂B).2
      linarith
    have ha₃Upper : a₃ ≤ αStar + B := by
      have ha₃Bounds : a₃ - αStar ≤ B := (abs_le.mp ha₃B).2
      linarith
    exact max_le ha₁Upper (max_le ha₂Upper ha₃Upper)
  have hξAbs : |ξ - αStar| ≤ B := by
    -- Any convex-hull witness of the current window stays inside the block radius.
    rw [abs_le]
    constructor <;> linarith [hξIcc.1, hξIcc.2, hLowerB, hUpperB]
  have hB_ltδ : B < δ := by
    -- The block radius is strictly smaller than the derivative-control radius.
    dsimp [B]
    exact max_lt_iff.mpr ⟨ha₁, max_lt_iff.mpr ⟨ha₂, ha₃⟩⟩
  have hiter2_diff :
      |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| ≤ M3 * B := by
    by_cases hξeq : ξ = αStar
    · -- At the center point the denominator already equals the stationary coefficient exactly.
      rw [hξeq, sub_self, abs_zero]
      positivity
    · have hiter2_cont : Continuous (iteratedDeriv 2 φ) := by
        -- The second derivative is continuous because `φ` is `C⁴`.
        simpa using h_smooth.continuous_iteratedDeriv 2 (by norm_num)
      have hiter2_diffble : Differentiable ℝ (iteratedDeriv 2 φ) := by
        -- The same smoothness makes the second derivative differentiable everywhere.
        exact h_smooth.differentiable_iteratedDeriv 2 (by norm_num)
      rcases lt_or_gt_of_ne hξeq with hlt | hgt
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 2 φ) ξ αStar hlt hiter2_cont.continuousOn
            hiter2_diffble.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          have hξLower : αStar - B ≤ ξ := by
            have hξLower' : -B ≤ ξ - αStar := (abs_le.mp hξAbs).1
            linarith
          constructor
          · linarith [hξLower, hζ.1]
          · linarith [hζ.2, hB_nonneg]
        have hζδ : ζ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
          constructor <;> linarith [hζIcc.1, hζIcc.2, hB_ltδ]
        have hζBound : |iteratedDeriv 3 φ ζ| ≤ M3 := (hLocalBounds ζ hζδ).2.1
        have hζEq' :
            iteratedDeriv 3 φ ζ =
              (iteratedDeriv 2 φ αStar - iteratedDeriv 2 φ ξ) / (αStar - ξ) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 3 φ ζ| =
              |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| / (αStar - ξ) := by
          calc
            |iteratedDeriv 3 φ ζ| =
                |-(iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar) / (αStar - ξ)| := by
                  rw [hζEq']
                  ring_nf
            _ =
                |(iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar) / (αStar - ξ)| := by
                  rw [show
                    -(iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar) / (αStar - ξ) =
                      -((iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar) / (αStar - ξ)) by
                        ring, abs_neg]
            _ =
                |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| / (αStar - ξ) := by
                  rw [abs_div, abs_of_pos (sub_pos.mpr hlt)]
        have hdist : αStar - ξ ≤ B := by
          simpa [abs_of_neg (sub_neg.mpr hlt)] using hξAbs
        have hαξ : αStar ≠ ξ := by
          intro hEq
          exact hξeq hEq.symm
        calc
          |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar|
              = (|iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| / (αStar - ξ)) *
                  (αStar - ξ) := by
                    field_simp [sub_ne_zero.mpr hαξ]
          _ = |iteratedDeriv 3 φ ζ| * (αStar - ξ) := by
                rw [← hratio]
          _ ≤ M3 * B := by
                nlinarith [hζBound, hdist, hM3_nonneg]
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 2 φ) αStar ξ hgt hiter2_cont.continuousOn
            hiter2_diffble.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          have hξUpper : ξ ≤ αStar + B := by
            have hξUpper' : ξ - αStar ≤ B := (abs_le.mp hξAbs).2
            linarith
          constructor
          · linarith [hζ.1, hB_nonneg]
          · linarith [hζ.2, hξUpper]
        have hζδ : ζ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
          constructor <;> linarith [hζIcc.1, hζIcc.2, hB_ltδ]
        have hζBound : |iteratedDeriv 3 φ ζ| ≤ M3 := (hLocalBounds ζ hζδ).2.1
        have hζEq' :
            iteratedDeriv 3 φ ζ =
              (iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar) / (ξ - αStar) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 3 φ ζ| =
              |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| / (ξ - αStar) := by
          rw [hζEq', abs_div, abs_of_pos (sub_pos.mpr hgt)]
        have hdist : ξ - αStar ≤ B := by
          simpa [abs_of_pos (sub_pos.mpr hgt)] using hξAbs
        calc
          |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar|
              = (|iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| / (ξ - αStar)) *
                  (ξ - αStar) := by
                    field_simp [sub_ne_zero.mpr hξeq]
          _ = |iteratedDeriv 3 φ ζ| * (ξ - αStar) := by
                rw [← hratio]
          _ ≤ M3 * B := by
                nlinarith [hζBound, hdist, hM3_nonneg]
  -- Rewrite the live denominator through the convex-hull witness and divide the derivative
  -- difference by `2`.
  calc
    |quadraticInterpolationStepDenominator φ a₁ a₂ a₃ - iteratedDeriv 2 φ αStar / 2|
        = |(iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar) / 2| := by
            rw [hDξ]
            ring_nf
    _ = |iteratedDeriv 2 φ ξ - iteratedDeriv 2 φ αStar| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (M3 * B) / 2 := by
          exact div_le_div_of_nonneg_right hiter2_diff (by norm_num)
    _ ≤ M3 * B := by
          nlinarith [hM3_nonneg, hB_nonneg]

/-- Helper for Chapter02 Theorem 2.4.3: inside the local derivative-control basin, the derivative
of the interpolation error at `αStar` is bounded by the square of the current three-point error
radius. This is the denominator-free analytic bridge needed before any scalar recurrence work. -/
lemma quadraticInterpolationDerivError_abs_le_maxSq_ofLocalThirdBound
    {φ : ℝ → ℝ} {αStar δ M3 a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 4 φ)
    (ha₁ : |a₁ - αStar| < δ)
    (ha₂ : |a₂ - αStar| < δ)
    (ha₃ : |a₃ - αStar| < δ)
    (hThirdBound :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        |iteratedDeriv 3 φ y| ≤ M3) :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar|
      ≤ (8 * M3) * B ^ (2 : ℕ) := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  let p := quadraticInterpolationInterpolant φ a₁ a₂ a₃
  let g : ℝ → ℝ := φ - p
  have hp_smooth : ContDiff ℝ 4 p := by
    -- The interpolant is a quadratic polynomial with constant coefficients in `x`.
    dsimp only [p]
    fun_prop [quadraticInterpolationInterpolant]
  have hg_smooth : ContDiff ℝ 4 g := by
    -- The interpolation error inherits the same smoothness as `φ`.
    change ContDiff ℝ 4 (fun x ↦ φ x - p x)
    exact h_smooth.sub hp_smooth
  have hg_cont : Continuous g := by
    -- The interpolation error is continuous on every closed interval needed below.
    exact hg_smooth.continuous
  have hg1_cont : Continuous (iteratedDeriv 1 g) := by
    -- The first derivative is continuous because the interpolation error is `C⁴`.
    simpa using hg_smooth.continuous_iteratedDeriv 1 (by norm_num)
  have hg1_diff : Differentiable ℝ (iteratedDeriv 1 g) := by
    -- The same smoothness makes the first derivative differentiable everywhere.
    exact hg_smooth.differentiable_iteratedDeriv 1 (by norm_num)
  have hg2_cont : Continuous (iteratedDeriv 2 g) := by
    -- The second derivative is also continuous on `ℝ`.
    simpa using hg_smooth.continuous_iteratedDeriv 2 (by norm_num)
  have hg2_diff : Differentiable ℝ (iteratedDeriv 2 g) := by
    -- And its derivative is the third derivative of the interpolation error.
    exact hg_smooth.differentiable_iteratedDeriv 2 (by norm_num)
  have hB_nonneg : 0 ≤ B := by
    -- The block maximum of absolute errors is nonnegative by construction.
    dsimp [B]
    positivity
  have ha₁B : |a₁ - αStar| ≤ B := by
    -- Each node error is one of the entries defining the block maximum.
    dsimp [B]
    exact le_max_left _ _
  have ha₂B : |a₂ - αStar| ≤ B := by
    -- The middle node error sits in the right branch of the same maximum.
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have ha₃B : |a₃ - αStar| ≤ B := by
    -- The right node error is the final entry of the same maximum.
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_ltδ : B < δ := by
    -- The block maximum is strictly smaller than the basin radius because each node is.
    dsimp [B]
    exact max_lt_iff.mpr ⟨ha₁, max_lt_iff.mpr ⟨ha₂, ha₃⟩⟩
  have ha₁I : a₁ ∈ Set.Icc (αStar - B) (αStar + B) := by
    -- Rewriting the absolute bound gives the ambient block interval for the first node.
    rw [abs_le] at ha₁B
    constructor <;> linarith
  have ha₂I : a₂ ∈ Set.Icc (αStar - B) (αStar + B) := by
    -- The same interval bound holds for the middle node.
    rw [abs_le] at ha₂B
    constructor <;> linarith
  have ha₃I : a₃ ∈ Set.Icc (αStar - B) (αStar + B) := by
    -- And likewise for the third node.
    rw [abs_le] at ha₃B
    constructor <;> linarith
  have hM3_nonneg : 0 ≤ M3 := by
    -- A bound on an absolute value forces the scalar majorant `M3` to be nonnegative.
    have hBound₁ := hThirdBound a₁ (mem_Icc_of_abs_sub_lt ha₁)
    exact le_trans (abs_nonneg _) hBound₁
  have hg_left : g a₁ = 0 := by
    -- The interpolation error vanishes at the left node because the interpolant matches `φ`.
    simp [g, p, quadraticInterpolationInterpolant_apply_left]
  have hg_middle : g a₂ = 0 := by
    -- The middle node is another exact interpolation point.
    simpa [g, p] using
      sub_eq_zero.mpr
        (quadraticInterpolationInterpolant_apply_middle h12 h13 h23).symm
  have hRolle :
      ∃ c, c ∈ Set.Icc (αStar - B) (αStar + B) ∧ deriv g c = 0 := by
    -- Rolle's theorem on the first two interpolation nodes gives one zero of the derivative
    -- inside the same block interval.
    rcases lt_or_gt_of_ne h12 with h12lt | h21lt
    · obtain ⟨c, hc, hczero⟩ :=
        exists_deriv_eq_zero h12lt hg_cont.continuousOn
          (by simpa [hg_left] using hg_middle.symm)
      refine ⟨c, ?_, hczero⟩
      constructor <;> linarith [ha₁I.1, ha₁I.2, ha₂I.1, ha₂I.2, hc.1, hc.2]
    · obtain ⟨c, hc, hczero⟩ :=
        exists_deriv_eq_zero h21lt hg_cont.continuousOn
          (by simpa [hg_middle] using hg_left.symm)
      refine ⟨c, ?_, hczero⟩
      constructor <;> linarith [ha₁I.1, ha₁I.2, ha₂I.1, ha₂I.2, hc.1, hc.2]
  have hSecondZero :
      ∃ ξ, ξ ∈ Set.Icc (αStar - B) (αStar + B) ∧ iteratedDeriv 2 g ξ = 0 := by
    -- The denominator witness from the already-proved Rolle package is exactly a zero of the
    -- second derivative of the interpolation error.
    rcases
      eq_halfIteratedDerivTwo_atHull h12 h13 h23 (h_smooth.of_le (by norm_num)) with
      ⟨ξ, hξ, hDξ⟩
    let lower : ℝ := min a₁ (min a₂ a₃)
    let upper : ℝ := max a₁ (max a₂ a₃)
    have hLowerUpper : lower ≤ upper := by
      -- The three-point convex hull is nonempty.
      dsimp [lower, upper]
      exact le_trans (min_le_left _ _) (le_max_left _ _)
    have hξIcc : ξ ∈ Set.Icc lower upper := by
      -- Convert the unordered convex-hull interval to the ordered one.
      simpa [Set.uIcc, lower, upper, min_eq_left hLowerUpper, max_eq_right hLowerUpper] using hξ
    have hLowerB : αStar - B ≤ lower := by
      -- Every sample point lies in the block interval, so the left hull endpoint does too.
      dsimp [lower]
      exact le_min ha₁I.1 (le_min ha₂I.1 ha₃I.1)
    have hUpperB : upper ≤ αStar + B := by
      -- The same interval contains the right hull endpoint.
      dsimp [upper]
      exact max_le ha₁I.2 (max_le ha₂I.2 ha₃I.2)
    have hξB : ξ ∈ Set.Icc (αStar - B) (αStar + B) := by
      exact ⟨le_trans hLowerB hξIcc.1, le_trans hξIcc.2 hUpperB⟩
    have hp_second :
        iteratedDeriv 2 p ξ = 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
      -- The interpolant has constant second derivative equal to twice the denominator owner.
      simpa [p] using
        congrArg (fun f : ℝ → ℝ ↦ f ξ) iteratedDerivTwo_quadraticInterpolationInterpolant
    have hsub :
        iteratedDeriv 2 g ξ = iteratedDeriv 2 φ ξ - iteratedDeriv 2 p ξ := by
      -- Rewrite the second derivative of the interpolation error as the difference of the two
      -- second derivatives.
      simpa [g] using
        iteratedDeriv_sub (h_smooth.of_le (by norm_num)).contDiffAt
          (hp_smooth.of_le (by norm_num)).contDiffAt
    refine ⟨ξ, hξB, ?_⟩
    calc
      iteratedDeriv 2 g ξ = iteratedDeriv 2 φ ξ - iteratedDeriv 2 p ξ := hsub
      _ = iteratedDeriv 2 φ ξ - 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
            rw [hp_second]
      _ = 0 := by
            rw [hDξ]
            ring
  rcases hRolle with ⟨c, hcIcc, hczero⟩
  rcases hSecondZero with ⟨ξ, hξIcc, hξzero⟩
  have hcAbs : |c - αStar| ≤ B := by
    -- The Rolle witness stays in the same block interval.
    rw [abs_le]
    constructor <;> linarith [hcIcc.1, hcIcc.2]
  have hFirstBridge :
      ∃ η, η ∈ Set.Icc (αStar - B) (αStar + B) ∧
        |deriv g αStar| ≤ |iteratedDeriv 2 g η| * B := by
    -- Compare the derivative at `αStar` to the nearby derivative zero given by Rolle.
    by_cases hαc : αStar = c
    · refine ⟨αStar, by simpa [hαc] using hcIcc, ?_⟩
      have hderiv_zero : deriv g αStar = 0 := by simpa [hαc] using hczero
      rw [hderiv_zero, abs_zero]
      positivity
    · rcases lt_or_gt_of_ne hαc with hαlt | hclt
      · obtain ⟨η, hη, hηEq⟩ :=
          @exists_deriv_eq_slope (deriv g) αStar c hαlt
            (by simpa [iteratedDeriv_one] using hg1_cont.continuousOn)
            (by
              simpa [iteratedDeriv_one] using hg1_diff.differentiableOn)
        have hηIcc : η ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hcIcc.1, hcIcc.2, hη.1, hη.2]
        refine ⟨η, hηIcc, ?_⟩
        have hηEq' :
            iteratedDeriv 2 g η = (deriv g c - deriv g αStar) / (c - αStar) := by
          simpa [iteratedDeriv_one, iteratedDeriv_succ] using hηEq
        have hratio :
            |iteratedDeriv 2 g η| = |deriv g αStar| / (c - αStar) := by
          calc
            |iteratedDeriv 2 g η| = |-deriv g αStar / (c - αStar)| := by
                rw [hηEq', hczero, zero_sub]
            _ = |deriv g αStar / (c - αStar)| := by
                rw [show -deriv g αStar / (c - αStar) =
                    -(deriv g αStar / (c - αStar)) by ring, abs_neg]
            _ = |deriv g αStar| / (c - αStar) := by
                rw [abs_div, abs_of_pos (sub_pos.mpr hαlt)]
        have hdist : c - αStar ≤ B := by
          simpa [abs_of_pos (sub_pos.mpr hαlt)] using hcAbs
        calc
          |deriv g αStar| = (|deriv g αStar| / (c - αStar)) * (c - αStar) := by
              field_simp [sub_ne_zero.mpr hαc]
          _ = |iteratedDeriv 2 g η| * (c - αStar) := by rw [hratio]
          _ ≤ |iteratedDeriv 2 g η| * B := by
                gcongr
      · obtain ⟨η, hη, hηEq⟩ :=
          @exists_deriv_eq_slope (deriv g) c αStar hclt
            (by simpa [iteratedDeriv_one] using hg1_cont.continuousOn)
            (by
              simpa [iteratedDeriv_one] using hg1_diff.differentiableOn)
        have hηIcc : η ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hcIcc.1, hcIcc.2, hη.1, hη.2]
        refine ⟨η, hηIcc, ?_⟩
        have hcα : c ≠ αStar := by
          intro hEq
          exact hαc hEq.symm
        have hηEq' :
            iteratedDeriv 2 g η = (deriv g αStar - deriv g c) / (αStar - c) := by
          simpa [iteratedDeriv_one, iteratedDeriv_succ] using hηEq
        have hratio :
            |iteratedDeriv 2 g η| = |deriv g αStar| / (αStar - c) := by
          rw [hηEq', hczero, sub_zero, abs_div,
            abs_of_pos (sub_pos.mpr hclt)]
        have hdist : αStar - c ≤ B := by
          have hc_sub_neg : c - αStar < 0 := by
            linarith
          have hAbsEq : |c - αStar| = αStar - c := by
            rw [abs_of_neg hc_sub_neg]
            ring
          rw [hAbsEq] at hcAbs
          exact hcAbs
        calc
          |deriv g αStar| = (|deriv g αStar| / (αStar - c)) * (αStar - c) := by
              field_simp [sub_ne_zero.mpr hcα]
          _ = |iteratedDeriv 2 g η| * (αStar - c) := by rw [hratio]
          _ ≤ |iteratedDeriv 2 g η| * B := by
                gcongr
  rcases hFirstBridge with ⟨η, hηIcc, hηBound⟩
  have hthird_eq (x : ℝ) : iteratedDeriv 3 g x = iteratedDeriv 3 φ x := by
    -- The quadratic interpolant has vanishing third derivative, so the interpolation error shares
    -- the same third derivative as `φ`.
    have hsub :
        iteratedDeriv 3 g x = iteratedDeriv 3 φ x - iteratedDeriv 3 p x := by
      simpa [g] using
        iteratedDeriv_sub (h_smooth.of_le (by norm_num)).contDiffAt
          (hp_smooth.of_le (by norm_num)).contDiffAt
    calc
      iteratedDeriv 3 g x = iteratedDeriv 3 φ x - iteratedDeriv 3 p x := hsub
      _ = iteratedDeriv 3 φ x - 0 := by
            rw [show iteratedDeriv 3 p x = 0 by
                  simpa [p] using
                    congrArg (fun f : ℝ → ℝ ↦ f x)
                      iteratedDerivThree_quadraticInterpolationInterpolant]
      _ = iteratedDeriv 3 φ x := by ring
  have hSecondBridge : |iteratedDeriv 2 g η| ≤ (2 * M3) * B := by
    -- Compare the second derivative at `η` to the nearby zero at `ξ`, then use the third
    -- derivative bound on the whole block interval.
    by_cases hξη : ξ = η
    · rw [← hξη, hξzero, abs_zero]
      positivity
    · rcases lt_or_gt_of_ne hξη with hξη | hηξ
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 2 g) ξ η hξη hg2_cont.continuousOn
            hg2_diff.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hξIcc.1, hξIcc.2, hηIcc.1, hηIcc.2, hζ.1, hζ.2]
        have hζδ : ζ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
          constructor <;> linarith [hζIcc.1, hζIcc.2, hB_ltδ]
        have hζBound : |iteratedDeriv 3 g ζ| ≤ M3 := by
          rw [hthird_eq ζ]
          exact hThirdBound ζ hζδ
        have hζEq' :
            iteratedDeriv 3 g ζ = (iteratedDeriv 2 g η - iteratedDeriv 2 g ξ) / (η - ξ) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 3 g ζ| = |iteratedDeriv 2 g η| / (η - ξ) := by
          rw [hζEq', hξzero, sub_zero, abs_div,
            abs_of_pos (sub_pos.mpr hξη)]
        have hdist : η - ξ ≤ 2 * B := by
          linarith [hηIcc.1, hηIcc.2, hξIcc.1, hξIcc.2]
        calc
          |iteratedDeriv 2 g η| = (|iteratedDeriv 2 g η| / (η - ξ)) * (η - ξ) := by
              field_simp [sub_ne_zero.mpr hξη.ne']
          _ = |iteratedDeriv 3 g ζ| * (η - ξ) := by rw [← hratio]
          _ ≤ M3 * (2 * B) := by
                gcongr
          _ = (2 * M3) * B := by ring
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 2 g) η ξ hηξ hg2_cont.continuousOn
            hg2_diff.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hξIcc.1, hξIcc.2, hηIcc.1, hηIcc.2, hζ.1, hζ.2]
        have hζδ : ζ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
          constructor <;> linarith [hζIcc.1, hζIcc.2, hB_ltδ]
        have hζBound : |iteratedDeriv 3 g ζ| ≤ M3 := by
          rw [hthird_eq ζ]
          exact hThirdBound ζ hζδ
        have hζEq' :
            iteratedDeriv 3 g ζ = (iteratedDeriv 2 g ξ - iteratedDeriv 2 g η) / (ξ - η) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 3 g ζ| = |iteratedDeriv 2 g η| / (ξ - η) := by
          calc
            |iteratedDeriv 3 g ζ| = |-(iteratedDeriv 2 g η / (ξ - η))| := by
                rw [hζEq', hξzero]
                ring_nf
            _ = |iteratedDeriv 2 g η / (ξ - η)| := by rw [abs_neg]
            _ = |iteratedDeriv 2 g η| / (ξ - η) := by
                rw [abs_div, abs_of_pos (sub_pos.mpr hηξ)]
        have hdist : ξ - η ≤ 2 * B := by
          linarith [hηIcc.1, hηIcc.2, hξIcc.1, hξIcc.2]
        calc
          |iteratedDeriv 2 g η| = (|iteratedDeriv 2 g η| / (ξ - η)) * (ξ - η) := by
              field_simp [sub_ne_zero.mpr hηξ.ne']
          _ = |iteratedDeriv 3 g ζ| * (ξ - η) := by rw [← hratio]
          _ ≤ M3 * (2 * B) := by
                gcongr
          _ = (2 * M3) * B := by ring
  -- Combine the two local mean-value bounds and absorb the sharper constant into `8 * M3`.
  calc
    |deriv g αStar| ≤ ((2 * M3) * B) * B := by
      exact le_trans hηBound (mul_le_mul_of_nonneg_right hSecondBridge hB_nonneg)
    _ = (2 * M3) * B ^ (2 : ℕ) := by ring
    _ ≤ (8 * M3) * B ^ (2 : ℕ) := by
          have hBsq_nonneg : 0 ≤ B ^ (2 : ℕ) := sq_nonneg B
          nlinarith
    _ = (8 * M3) * B ^ (2 : ℕ) := rfl

/-- Helper for Chapter02 Theorem 2.4.3: if the third derivative vanishes at `αStar` and the
fourth derivative is locally bounded, then the interpolation-error derivative is cubic in the
current block maximum. This is the residual-form owner used after subtracting the shared cubic
Taylor model. -/
lemma quadraticInterpolationDerivError_abs_le_maxCube_ofLocalFourthBound
    {φ : ℝ → ℝ} {αStar δ M4 a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 4 φ)
    (hthird_zero : iteratedDeriv 3 φ αStar = 0)
    (ha₁ : |a₁ - αStar| < δ)
    (ha₂ : |a₂ - αStar| < δ)
    (ha₃ : |a₃ - αStar| < δ)
    (hFourthBound :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        |iteratedDeriv 4 φ y| ≤ M4) :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar|
      ≤ (8 * M4) * B ^ (3 : ℕ) := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  let p := quadraticInterpolationInterpolant φ a₁ a₂ a₃
  let g : ℝ → ℝ := φ - p
  have hp_smooth : ContDiff ℝ 4 p := by
    -- The interpolant is a quadratic polynomial with constant coefficients in `x`.
    dsimp only [p]
    fun_prop [quadraticInterpolationInterpolant]
  have hg_smooth : ContDiff ℝ 4 g := by
    -- The interpolation error inherits the same smoothness as `φ`.
    change ContDiff ℝ 4 (fun x ↦ φ x - p x)
    exact h_smooth.sub hp_smooth
  have hg_cont : Continuous g := by
    -- The interpolation error is continuous on every closed interval used below.
    exact hg_smooth.continuous
  have hg1_cont : Continuous (iteratedDeriv 1 g) := by
    -- The first derivative is continuous because the interpolation error is `C⁴`.
    simpa using hg_smooth.continuous_iteratedDeriv 1 (by norm_num)
  have hg1_diff : Differentiable ℝ (iteratedDeriv 1 g) := by
    -- The first derivative is differentiable everywhere for the same reason.
    exact hg_smooth.differentiable_iteratedDeriv 1 (by norm_num)
  have hg2_cont : Continuous (iteratedDeriv 2 g) := by
    -- The second derivative is also continuous on `ℝ`.
    simpa using hg_smooth.continuous_iteratedDeriv 2 (by norm_num)
  have hg2_diff : Differentiable ℝ (iteratedDeriv 2 g) := by
    -- Its derivative is the third derivative of the interpolation error.
    exact hg_smooth.differentiable_iteratedDeriv 2 (by norm_num)
  have hg3_cont : Continuous (iteratedDeriv 3 g) := by
    -- The third derivative is continuous because the interpolation error is still `C⁴`.
    simpa using hg_smooth.continuous_iteratedDeriv 3 (by norm_num)
  have hg3_diff : Differentiable ℝ (iteratedDeriv 3 g) := by
    -- And its derivative is the fourth derivative of the interpolation error.
    exact hg_smooth.differentiable_iteratedDeriv 3 (by norm_num)
  have hB_nonneg : 0 ≤ B := by
    -- The block maximum of absolute errors is nonnegative by construction.
    dsimp [B]
    positivity
  have ha₁B : |a₁ - αStar| ≤ B := by
    -- Each node error is one of the entries defining the block maximum.
    dsimp [B]
    exact le_max_left _ _
  have ha₂B : |a₂ - αStar| ≤ B := by
    -- The middle node error sits in the right branch of the same maximum.
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have ha₃B : |a₃ - αStar| ≤ B := by
    -- The right node error is the final entry of the same maximum.
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hB_ltδ : B < δ := by
    -- The block maximum is strictly smaller than the basin radius because each node is.
    dsimp [B]
    exact max_lt_iff.mpr ⟨ha₁, max_lt_iff.mpr ⟨ha₂, ha₃⟩⟩
  have ha₁I : a₁ ∈ Set.Icc (αStar - B) (αStar + B) := by
    -- Rewrite the absolute bound as the ambient block interval for the first node.
    rw [abs_le] at ha₁B
    constructor <;> linarith
  have ha₂I : a₂ ∈ Set.Icc (αStar - B) (αStar + B) := by
    -- The same interval bound holds for the middle node.
    rw [abs_le] at ha₂B
    constructor <;> linarith
  have ha₃I : a₃ ∈ Set.Icc (αStar - B) (αStar + B) := by
    -- And likewise for the third node.
    rw [abs_le] at ha₃B
    constructor <;> linarith
  have hM4_nonneg : 0 ≤ M4 := by
    -- A bound on an absolute value forces the scalar majorant `M4` to be nonnegative.
    have hBound₁ := hFourthBound a₁ (mem_Icc_of_abs_sub_lt ha₁)
    exact le_trans (abs_nonneg _) hBound₁
  have hg_left : g a₁ = 0 := by
    -- The interpolation error vanishes at the left node because the interpolant matches `φ`.
    simp [g, p, quadraticInterpolationInterpolant_apply_left]
  have hg_middle : g a₂ = 0 := by
    -- The middle node is another exact interpolation point.
    simpa [g, p] using
      sub_eq_zero.mpr
        (quadraticInterpolationInterpolant_apply_middle h12 h13 h23).symm
  have hRolle :
      ∃ c, c ∈ Set.Icc (αStar - B) (αStar + B) ∧ deriv g c = 0 := by
    -- Rolle's theorem on the first two interpolation nodes gives one zero of the derivative
    -- inside the same block interval.
    rcases lt_or_gt_of_ne h12 with h12lt | h21lt
    · obtain ⟨c, hc, hczero⟩ :=
        exists_deriv_eq_zero h12lt hg_cont.continuousOn
          (by simpa [hg_left] using hg_middle.symm)
      refine ⟨c, ?_, hczero⟩
      constructor <;> linarith [ha₁I.1, ha₁I.2, ha₂I.1, ha₂I.2, hc.1, hc.2]
    · obtain ⟨c, hc, hczero⟩ :=
        exists_deriv_eq_zero h21lt hg_cont.continuousOn
          (by simpa [hg_middle] using hg_left.symm)
      refine ⟨c, ?_, hczero⟩
      constructor <;> linarith [ha₁I.1, ha₁I.2, ha₂I.1, ha₂I.2, hc.1, hc.2]
  have hSecondZero :
      ∃ ξ, ξ ∈ Set.Icc (αStar - B) (αStar + B) ∧ iteratedDeriv 2 g ξ = 0 := by
    -- The denominator witness from the already-proved Rolle package is exactly a zero of the
    -- second derivative of the interpolation error.
    rcases
      StepDenominator.eq_halfIteratedDerivTwo_atHull h12 h13 h23
        (h_smooth.of_le (by norm_num)) with
      ⟨ξ, hξ, hDξ⟩
    let lower : ℝ := min a₁ (min a₂ a₃)
    let upper : ℝ := max a₁ (max a₂ a₃)
    have hLowerUpper : lower ≤ upper := by
      -- The three-point convex hull is nonempty.
      dsimp [lower, upper]
      exact le_trans (min_le_left _ _) (le_max_left _ _)
    have hξIcc : ξ ∈ Set.Icc lower upper := by
      -- Convert the unordered convex-hull interval to the ordered one.
      simpa [Set.uIcc, lower, upper, min_eq_left hLowerUpper, max_eq_right hLowerUpper] using hξ
    have hLowerB : αStar - B ≤ lower := by
      -- Every sample point lies in the block interval, so the left hull endpoint does too.
      dsimp [lower]
      exact le_min ha₁I.1 (le_min ha₂I.1 ha₃I.1)
    have hUpperB : upper ≤ αStar + B := by
      -- The same interval contains the right hull endpoint.
      dsimp [upper]
      exact max_le ha₁I.2 (max_le ha₂I.2 ha₃I.2)
    have hξB : ξ ∈ Set.Icc (αStar - B) (αStar + B) := by
      exact ⟨le_trans hLowerB hξIcc.1, le_trans hξIcc.2 hUpperB⟩
    have hp_second :
        iteratedDeriv 2 p ξ = 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
      -- The interpolant has constant second derivative equal to twice the denominator owner.
      simpa [p] using
        congrArg (fun f : ℝ → ℝ ↦ f ξ) iteratedDerivTwo_quadraticInterpolationInterpolant
    have hsub :
        iteratedDeriv 2 g ξ = iteratedDeriv 2 φ ξ - iteratedDeriv 2 p ξ := by
      -- Rewrite the second derivative of the interpolation error as the difference of the two
      -- second derivatives.
      simpa [g] using
        iteratedDeriv_sub (h_smooth.of_le (by norm_num)).contDiffAt
          (hp_smooth.of_le (by norm_num)).contDiffAt
    refine ⟨ξ, hξB, ?_⟩
    calc
      iteratedDeriv 2 g ξ = iteratedDeriv 2 φ ξ - iteratedDeriv 2 p ξ := hsub
      _ = iteratedDeriv 2 φ ξ - 2 * quadraticInterpolationStepDenominator φ a₁ a₂ a₃ := by
            rw [hp_second]
      _ = 0 := by
            rw [hDξ]
            ring
  rcases hRolle with ⟨c, hcIcc, hczero⟩
  rcases hSecondZero with ⟨ξ, hξIcc, hξzero⟩
  have hcAbs : |c - αStar| ≤ B := by
    -- The Rolle witness stays in the same block interval.
    rw [abs_le]
    constructor <;> linarith [hcIcc.1, hcIcc.2]
  have hFirstBridge :
      ∃ η, η ∈ Set.Icc (αStar - B) (αStar + B) ∧
        |deriv g αStar| ≤ |iteratedDeriv 2 g η| * B := by
    -- Compare the derivative at `αStar` to the nearby derivative zero given by Rolle.
    by_cases hαc : αStar = c
    · refine ⟨αStar, by simpa [hαc] using hcIcc, ?_⟩
      have hderiv_zero : deriv g αStar = 0 := by simpa [hαc] using hczero
      rw [hderiv_zero, abs_zero]
      positivity
    · rcases lt_or_gt_of_ne hαc with hαlt | hclt
      · obtain ⟨η, hη, hηEq⟩ :=
          @exists_deriv_eq_slope (deriv g) αStar c hαlt
            (by simpa [iteratedDeriv_one] using hg1_cont.continuousOn)
            (by
              simpa [iteratedDeriv_one] using hg1_diff.differentiableOn)
        have hηIcc : η ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hcIcc.1, hcIcc.2, hη.1, hη.2]
        refine ⟨η, hηIcc, ?_⟩
        have hηEq' :
            iteratedDeriv 2 g η = (deriv g c - deriv g αStar) / (c - αStar) := by
          simpa [iteratedDeriv_one, iteratedDeriv_succ] using hηEq
        have hratio :
            |iteratedDeriv 2 g η| = |deriv g αStar| / (c - αStar) := by
          calc
            |iteratedDeriv 2 g η| = |-deriv g αStar / (c - αStar)| := by
                rw [hηEq', hczero, zero_sub]
            _ = |deriv g αStar / (c - αStar)| := by
                rw [show -deriv g αStar / (c - αStar) =
                    -(deriv g αStar / (c - αStar)) by ring, abs_neg]
            _ = |deriv g αStar| / (c - αStar) := by
                rw [abs_div, abs_of_pos (sub_pos.mpr hαlt)]
        have hdist : c - αStar ≤ B := by
          simpa [abs_of_pos (sub_pos.mpr hαlt)] using hcAbs
        calc
          |deriv g αStar| = (|deriv g αStar| / (c - αStar)) * (c - αStar) := by
              field_simp [sub_ne_zero.mpr hαc]
          _ = |iteratedDeriv 2 g η| * (c - αStar) := by rw [hratio]
          _ ≤ |iteratedDeriv 2 g η| * B := by
                gcongr
      · obtain ⟨η, hη, hηEq⟩ :=
          @exists_deriv_eq_slope (deriv g) c αStar hclt
            (by simpa [iteratedDeriv_one] using hg1_cont.continuousOn)
            (by
              simpa [iteratedDeriv_one] using hg1_diff.differentiableOn)
        have hηIcc : η ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hcIcc.1, hcIcc.2, hη.1, hη.2]
        refine ⟨η, hηIcc, ?_⟩
        have hcα : c ≠ αStar := by
          intro hEq
          exact hαc hEq.symm
        have hηEq' :
            iteratedDeriv 2 g η = (deriv g αStar - deriv g c) / (αStar - c) := by
          simpa [iteratedDeriv_one, iteratedDeriv_succ] using hηEq
        have hratio :
            |iteratedDeriv 2 g η| = |deriv g αStar| / (αStar - c) := by
          rw [hηEq', hczero, sub_zero, abs_div,
            abs_of_pos (sub_pos.mpr hclt)]
        have hdist : αStar - c ≤ B := by
          have hc_sub_neg : c - αStar < 0 := by
            linarith
          have hAbsEq : |c - αStar| = αStar - c := by
            rw [abs_of_neg hc_sub_neg]
            ring
          rw [hAbsEq] at hcAbs
          exact hcAbs
        calc
          |deriv g αStar| = (|deriv g αStar| / (αStar - c)) * (αStar - c) := by
              field_simp [sub_ne_zero.mpr hcα]
          _ = |iteratedDeriv 2 g η| * (αStar - c) := by rw [hratio]
          _ ≤ |iteratedDeriv 2 g η| * B := by
                gcongr
  rcases hFirstBridge with ⟨η, hηIcc, hηBound⟩
  have hthird_eq (x : ℝ) : iteratedDeriv 3 g x = iteratedDeriv 3 φ x := by
    -- The quadratic interpolant has vanishing third derivative, so the interpolation error shares
    -- the same third derivative as `φ`.
    have hsub :
        iteratedDeriv 3 g x = iteratedDeriv 3 φ x - iteratedDeriv 3 p x := by
      simpa [g] using
        iteratedDeriv_sub (h_smooth.of_le (by norm_num)).contDiffAt
          (hp_smooth.of_le (by norm_num)).contDiffAt
    calc
      iteratedDeriv 3 g x = iteratedDeriv 3 φ x - iteratedDeriv 3 p x := hsub
      _ = iteratedDeriv 3 φ x - 0 := by
            rw [show iteratedDeriv 3 p x = 0 by
                  simpa [p] using
                    congrArg (fun f : ℝ → ℝ ↦ f x)
                      iteratedDerivThree_quadraticInterpolationInterpolant]
      _ = iteratedDeriv 3 φ x := by ring
  have hfourth_eq (x : ℝ) : iteratedDeriv 4 g x = iteratedDeriv 4 φ x := by
    -- The same vanishing holds one derivative later.
    have hsub :
        iteratedDeriv 4 g x = iteratedDeriv 4 φ x - iteratedDeriv 4 p x := by
      simpa [g] using iteratedDeriv_sub h_smooth.contDiffAt hp_smooth.contDiffAt
    calc
      iteratedDeriv 4 g x = iteratedDeriv 4 φ x - iteratedDeriv 4 p x := hsub
      _ = iteratedDeriv 4 φ x - 0 := by
            rw [show iteratedDeriv 4 p x = 0 by
                  simpa [p] using
                    congrArg (fun f : ℝ → ℝ ↦ f x)
                      iteratedDerivFour_quadraticInterpolationInterpolant]
      _ = iteratedDeriv 4 φ x := by ring
  have hthird_zero_g : iteratedDeriv 3 g αStar = 0 := by
    -- Subtracting a quadratic interpolant preserves the vanishing cubic derivative at `αStar`.
    rw [hthird_eq αStar, hthird_zero]
  have hThirdBoundLocal :
      ∀ y ∈ Set.Icc (αStar - B) (αStar + B),
        |iteratedDeriv 3 g y| ≤ M4 * B := by
    -- One mean-value step upgrades the fourth-derivative bound into a local cubic-derivative
    -- bound because the cubic derivative vanishes at `αStar`.
    intro y hy
    by_cases hyEq : y = αStar
    · rw [hyEq, hthird_zero_g, abs_zero]
      positivity
    · rcases lt_or_gt_of_ne hyEq with hlt | hgt
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 3 g) y αStar hlt hg3_cont.continuousOn
            hg3_diff.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hy.1, hy.2, hζ.1, hζ.2]
        have hζδ : ζ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
          constructor <;> linarith [hζIcc.1, hζIcc.2, hB_ltδ]
        have hζBound : |iteratedDeriv 4 g ζ| ≤ M4 := by
          rw [hfourth_eq ζ]
          exact hFourthBound ζ hζδ
        have hζEq' :
            iteratedDeriv 4 g ζ =
              (iteratedDeriv 3 g αStar - iteratedDeriv 3 g y) / (αStar - y) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 4 g ζ| = |iteratedDeriv 3 g y| / (αStar - y) := by
          calc
            |iteratedDeriv 4 g ζ| = |-(iteratedDeriv 3 g y / (αStar - y))| := by
                rw [hζEq', hthird_zero_g]
                ring_nf
            _ = |iteratedDeriv 3 g y / (αStar - y)| := by rw [abs_neg]
            _ = |iteratedDeriv 3 g y| / (αStar - y) := by
                rw [abs_div, abs_of_pos (sub_pos.mpr hlt)]
        have hdist : αStar - y ≤ B := by
          linarith [hy.1]
        have hy_ne' : αStar - y ≠ 0 := by
          apply sub_ne_zero.mpr
          intro hEq
          exact hyEq hEq.symm
        calc
          |iteratedDeriv 3 g y| = (|iteratedDeriv 3 g y| / (αStar - y)) * (αStar - y) := by
              field_simp [hy_ne']
          _ = |iteratedDeriv 4 g ζ| * (αStar - y) := by rw [← hratio]
          _ ≤ M4 * B := by
                nlinarith [hζBound, hdist, hM4_nonneg]
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 3 g) αStar y hgt hg3_cont.continuousOn
            hg3_diff.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hy.1, hy.2, hζ.1, hζ.2]
        have hζδ : ζ ∈ Set.Icc (αStar - δ) (αStar + δ) := by
          constructor <;> linarith [hζIcc.1, hζIcc.2, hB_ltδ]
        have hζBound : |iteratedDeriv 4 g ζ| ≤ M4 := by
          rw [hfourth_eq ζ]
          exact hFourthBound ζ hζδ
        have hζEq' :
            iteratedDeriv 4 g ζ =
              (iteratedDeriv 3 g y - iteratedDeriv 3 g αStar) / (y - αStar) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 4 g ζ| = |iteratedDeriv 3 g y| / (y - αStar) := by
          rw [hζEq', hthird_zero_g, sub_zero, abs_div, abs_of_pos (sub_pos.mpr hgt)]
        have hdist : y - αStar ≤ B := by
          linarith [hy.2]
        calc
          |iteratedDeriv 3 g y| = (|iteratedDeriv 3 g y| / (y - αStar)) * (y - αStar) := by
              field_simp [sub_ne_zero.mpr hyEq]
          _ = |iteratedDeriv 4 g ζ| * (y - αStar) := by rw [← hratio]
          _ ≤ M4 * B := by
                nlinarith [hζBound, hdist, hM4_nonneg]
  have hSecondBridge : |iteratedDeriv 2 g η| ≤ (2 * M4) * B ^ (2 : ℕ) := by
    -- Compare the second derivative at `η` to the nearby zero at `ξ`, then use the local
    -- cubic-derivative bound derived from the fourth derivative.
    by_cases hξη : ξ = η
    · rw [← hξη, hξzero, abs_zero]
      positivity
    · rcases lt_or_gt_of_ne hξη with hξη | hηξ
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 2 g) ξ η hξη hg2_cont.continuousOn
            hg2_diff.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hξIcc.1, hξIcc.2, hηIcc.1, hηIcc.2, hζ.1, hζ.2]
        have hζBound : |iteratedDeriv 3 g ζ| ≤ M4 * B := hThirdBoundLocal ζ hζIcc
        have hζEq' :
            iteratedDeriv 3 g ζ = (iteratedDeriv 2 g η - iteratedDeriv 2 g ξ) / (η - ξ) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 3 g ζ| = |iteratedDeriv 2 g η| / (η - ξ) := by
          rw [hζEq', hξzero, sub_zero, abs_div,
            abs_of_pos (sub_pos.mpr hξη)]
        have hdist : η - ξ ≤ 2 * B := by
          linarith [hηIcc.1, hηIcc.2, hξIcc.1, hξIcc.2]
        calc
          |iteratedDeriv 2 g η| = (|iteratedDeriv 2 g η| / (η - ξ)) * (η - ξ) := by
              field_simp [sub_ne_zero.mpr hξη.ne']
          _ = |iteratedDeriv 3 g ζ| * (η - ξ) := by rw [← hratio]
          _ ≤ (M4 * B) * (2 * B) := by
                gcongr
          _ = (2 * M4) * B ^ (2 : ℕ) := by ring
      · obtain ⟨ζ, hζ, hζEq⟩ :=
          @exists_deriv_eq_slope (iteratedDeriv 2 g) η ξ hηξ hg2_cont.continuousOn
            hg2_diff.differentiableOn
        have hζIcc : ζ ∈ Set.Icc (αStar - B) (αStar + B) := by
          constructor <;> linarith [hξIcc.1, hξIcc.2, hηIcc.1, hηIcc.2, hζ.1, hζ.2]
        have hζBound : |iteratedDeriv 3 g ζ| ≤ M4 * B := hThirdBoundLocal ζ hζIcc
        have hζEq' :
            iteratedDeriv 3 g ζ = (iteratedDeriv 2 g ξ - iteratedDeriv 2 g η) / (ξ - η) := by
          simpa [iteratedDeriv_succ] using hζEq
        have hratio :
            |iteratedDeriv 3 g ζ| = |iteratedDeriv 2 g η| / (ξ - η) := by
          calc
            |iteratedDeriv 3 g ζ| = |-(iteratedDeriv 2 g η / (ξ - η))| := by
                rw [hζEq', hξzero]
                ring_nf
            _ = |iteratedDeriv 2 g η / (ξ - η)| := by rw [abs_neg]
            _ = |iteratedDeriv 2 g η| / (ξ - η) := by
                rw [abs_div, abs_of_pos (sub_pos.mpr hηξ)]
        have hdist : ξ - η ≤ 2 * B := by
          linarith [hηIcc.1, hηIcc.2, hξIcc.1, hξIcc.2]
        calc
          |iteratedDeriv 2 g η| = (|iteratedDeriv 2 g η| / (ξ - η)) * (ξ - η) := by
              field_simp [sub_ne_zero.mpr hηξ.ne']
          _ = |iteratedDeriv 3 g ζ| * (ξ - η) := by rw [← hratio]
          _ ≤ (M4 * B) * (2 * B) := by
                gcongr
          _ = (2 * M4) * B ^ (2 : ℕ) := by ring
  -- Combine the two local mean-value bounds and absorb the sharper constant into `8 * M4`.
  calc
    |deriv g αStar| ≤ ((2 * M4) * B ^ (2 : ℕ)) * B := by
      exact le_trans hηBound (mul_le_mul_of_nonneg_right hSecondBridge hB_nonneg)
    _ = (2 * M4) * B ^ (3 : ℕ) := by ring
    _ ≤ (8 * M4) * B ^ (3 : ℕ) := by
          have hBcube_nonneg : 0 ≤ B ^ (3 : ℕ) := by positivity
          nlinarith
    _ = (8 * M4) * B ^ (3 : ℕ) := rfl

/-- Helper for Chapter02 Theorem 2.4.3: a local bound on the derivative of the interpolation
error converts directly into a one-step bound for `|αStar - quadraticInterpolationStep ...|` once
the local curvature lower bound controls the active interpolation denominator. -/
lemma quadraticInterpolationStepAbsError_le_of_derivErrorBound
    {φ : ℝ → ℝ} {αStar δ m M3 M4 a₁ a₂ a₃ C : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 2 φ)
    (h_stationary : deriv φ αStar = 0)
    (hm_pos : 0 < m)
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4)
    (ha₁ : |a₁ - αStar| < δ)
    (ha₂ : |a₂ - αStar| < δ)
    (ha₃ : |a₃ - αStar| < δ)
    (hDeriv :
      |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar| ≤ C) :
    |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| ≤ C / m := by
  let D := quadraticInterpolationStepDenominator φ a₁ a₂ a₃
  have hD_lower : m / 2 ≤ |D| := by
    -- The local curvature lower bound gives the only denominator estimate needed in the step
    -- error bridge.
    simpa [D] using
      quadraticInterpolationStepDenominator_abs_lowerBound_ofLocalCurvature
        h12 h13 h23 h_smooth hLocalBounds ha₁ ha₂ ha₃
  have hm_half_pos : 0 < m / 2 := by
    linarith
  have hD_ne : D ≠ 0 := by
    -- A positive lower bound on `|D|` rules out the totalized zero denominator.
    intro hD
    rw [hD, abs_zero] at hD_lower
    linarith
  have hDerivEq :
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
        -(2 * D * (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) := by
    -- Rewrite the derivative of the interpolation error through the centered-step owner exactly
    -- once, so the denominator bound can be used numerically.
    simpa [D] using
      deriv_sub_quadraticInterpolationInterpolant_eq_neg_centeredStep
        (h_smooth.of_le (by norm_num)) h_stationary hD_ne
  have hScale :
      |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar| =
        (2 * |D|) * |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| := by
    -- Taking absolute values turns the centered-step identity into a scalar product equality.
    calc
      |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar|
          = |2 * D * (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)| := by
              rw [hDerivEq, abs_neg]
      _ = |2 * D| * |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| := by
            rw [abs_mul]
      _ = (2 * |D|) * |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| := by
            simp [abs_mul, mul_left_comm, mul_comm]
  have hm_le : m ≤ 2 * |D| := by
    linarith
  have hmul : m * |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| ≤ C := by
    -- Replace the denominator factor `2 * |D|` by its lower bound `m`.
    calc
      m * |αStar - quadraticInterpolationStep φ a₁ a₂ a₃|
          ≤ (2 * |D|) * |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| := by
              exact mul_le_mul_of_nonneg_right hm_le (abs_nonneg _)
      _ = |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar| := by
            rw [hScale]
      _ ≤ C := hDeriv
  -- Divide by the positive curvature lower bound to finish the one-step estimate.
  have hmul' : |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| * m ≤ C := by
    simpa [mul_comm] using hmul
  exact (le_div_iff₀ hm_pos).2 hmul'

/-- Helper for Chapter02 Theorem 2.4.3: the denominator-free derivative-error bridge immediately
gives a one-step `O(B^2)` bound for the quadratic-interpolation update. -/
lemma quadraticInterpolationStepAbsError_le_maxSq_ofLocalThirdBound
    {φ : ℝ → ℝ} {αStar δ m M3 M4 a₁ a₂ a₃ : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (hm_pos : 0 < m)
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4)
    (ha₁ : |a₁ - αStar| < δ)
    (ha₂ : |a₂ - αStar| < δ)
    (ha₃ : |a₃ - αStar| < δ) :
    let B := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
    |αStar - quadraticInterpolationStep φ a₁ a₂ a₃| ≤
      ((8 * M3) / m) * B ^ (2 : ℕ) := by
  let B : ℝ := max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)
  have hDeriv :
      |deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar|
        ≤ (8 * M3) * B ^ (2 : ℕ) := by
    -- First use the denominator-free derivative estimate on the interpolation error.
    simpa [B] using
      quadraticInterpolationDerivError_abs_le_maxSq_ofLocalThirdBound
        h12 h13 h23 h_smooth ha₁ ha₂ ha₃
        (fun y hy ↦ (hLocalBounds y hy).2.1)
  -- Then divide by the local curvature lower bound supplied by the denominator estimate.
  calc
    |αStar - quadraticInterpolationStep φ a₁ a₂ a₃|
      ≤ ((8 * M3) * B ^ (2 : ℕ)) / m := by
          exact
            quadraticInterpolationStepAbsError_le_of_derivErrorBound
              h12 h13 h23 (h_smooth.of_le (by norm_num)) h_stationary hm_pos
              hLocalBounds ha₁ ha₂ ha₃ hDeriv
    _ = ((8 * M3) / m) * B ^ (2 : ℕ) := by
          field_simp [hm_pos.ne']

end StepDenominator

namespace NextError

/-- Helper for Chapter02 Theorem 2.4.3: a one-step pairwise-product estimate on the absolute
errors bounds the next error by the square of the current three-step block maximum. -/
lemma le_three_mul_blockMaxSq_of_pairwiseStepBound
    {α : ℕ → ℝ} {αStar C : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hstep :
      ∀ k : ℕ,
        |α (k + 3) - αStar| ≤
          C * (|α k - αStar| * |α (k + 1) - αStar| +
            |α (k + 1) - αStar| * |α (k + 2) - αStar| +
            |α (k + 2) - αStar| * |α k - αStar|)) :
    let B : ℕ → ℝ :=
      fun k ↦ max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)
    ∀ k : ℕ, |α (k + 3) - αStar| ≤ (3 * C) * (B k)^2 := by
  dsimp
  intro k
  let B : ℝ := max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)
  have hB_nonneg : 0 ≤ B := by
    -- The current three-step block maximum is nonnegative because it is built from absolute values.
    dsimp [B]
    positivity
  have hk0 : |α k - αStar| ≤ B := by
    -- Each of the three current errors is bounded by the block maximum.
    dsimp [B]
    exact le_max_left _ _
  have hk1 : |α (k + 1) - αStar| ≤ B := by
    -- The shifted first error is the middle entry in the same block maximum.
    dsimp [B]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hk2 : |α (k + 2) - αStar| ≤ B := by
    -- The shifted second error is the right entry of the same block maximum.
    dsimp [B]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- Bound each pairwise product by the square of the current block maximum.
  calc
    |α (k + 3) - αStar|
        ≤ C * (|α k - αStar| * |α (k + 1) - αStar| +
            |α (k + 1) - αStar| * |α (k + 2) - αStar| +
            |α (k + 2) - αStar| * |α k - αStar|) := hstep k
    _ ≤ C * (B * B + B * B + B * B) := by
          have h01 : |α k - αStar| * |α (k + 1) - αStar| ≤ B * B := by
            exact mul_le_mul hk0 hk1 (abs_nonneg _) hB_nonneg
          have h12 : |α (k + 1) - αStar| * |α (k + 2) - αStar| ≤ B * B := by
            exact mul_le_mul hk1 hk2 (abs_nonneg _) hB_nonneg
          have h20 : |α (k + 2) - αStar| * |α k - αStar| ≤ B * B := by
            exact mul_le_mul hk2 hk0 (abs_nonneg _) hB_nonneg
          nlinarith
    _ = (3 * C) * B ^ (2 : ℕ) := by
          ring_nf

end NextError

/-- Helper for Chapter02 Theorem 2.4.3: a nonnegative block-maximum sequence satisfying the
quadratic majorant recurrence `M (k + 1) ≤ C * (M k)^2` stays inside the chosen radius `δ` and
tends to `0` once `C * δ < 1`. This isolates the scalar basin-invariance step from the local
quadratic-interpolation algebra. -/
lemma blockMaxTendstoZero_of_threeStepQuadraticBound
    {M : ℕ → ℝ} {δ C : ℝ}
    (h_nonneg : ∀ k : ℕ, 0 ≤ M k)
    (h_zero : M 0 < δ)
    (hδ : 0 < δ)
    (hC_nonneg : 0 ≤ C)
    (hCδ : C * δ < 1)
    (hrec : ∀ k : ℕ, M (k + 1) ≤ C * (M k)^2) :
    (∀ k : ℕ, M k < δ) ∧ Tendsto M atTop (nhds 0) := by
  let ρ : ℝ := C * δ
  have hρ_nonneg : 0 ≤ ρ := mul_nonneg hC_nonneg hδ.le
  have hρ_lt_one : ρ < 1 := by
    -- The scalar recurrence contracts once the quadratic coefficient is small on the radius `δ`.
    simpa [ρ] using hCδ
  have hRadiusAndGeometric :
      ∀ n : ℕ, M n < δ ∧ M n ≤ δ * ρ ^ n := by
    intro n
    induction n with
    | zero =>
        refine ⟨h_zero, ?_⟩
        -- The initial block maximum is already inside the chosen basin.
        simpa [ρ] using (le_of_lt h_zero)
    | succ n hn =>
        rcases hn with ⟨hn_lt, hn_bound⟩
        have hnext_linearized : M (n + 1) ≤ ρ * M n := by
          -- Once `M n < δ`, the quadratic recurrence improves to a geometric one-step bound.
          calc
            M (n + 1) ≤ C * (M n)^2 := hrec n
            _ = (C * M n) * M n := by ring
            _ ≤ (C * δ) * M n := by
              have hC_bound : C * M n ≤ C * δ := by
                exact mul_le_mul_of_nonneg_left (le_of_lt hn_lt) hC_nonneg
              exact mul_le_mul_of_nonneg_right hC_bound (h_nonneg n)
            _ = ρ * M n := by
              simp [ρ]
        have hnext_bound : M (n + 1) ≤ δ * ρ ^ (n + 1) := by
          -- Iterating the linearized bound yields a geometric majorant.
          calc
            M (n + 1) ≤ ρ * M n := hnext_linearized
            _ ≤ ρ * (δ * ρ ^ n) := by
              exact mul_le_mul_of_nonneg_left hn_bound hρ_nonneg
            _ = δ * ρ ^ (n + 1) := by
              rw [pow_succ']
              ring
        have hpow_lt_one : ρ ^ (n + 1) < 1 := by
          exact pow_lt_one₀ hρ_nonneg hρ_lt_one (Nat.succ_ne_zero n)
        have hnext_lt : M (n + 1) < δ := by
          -- The geometric factor stays strictly below `1`, so the next block maximum remains
          -- inside the same basin.
          have hupper : δ * ρ ^ (n + 1) < δ := by
            simpa [one_mul] using mul_lt_mul_of_pos_left hpow_lt_one hδ
          exact lt_of_le_of_lt hnext_bound hupper
        exact ⟨hnext_lt, hnext_bound⟩
  have hRadius : ∀ k : ℕ, M k < δ := by
    -- Project the radius control from the combined radius-and-geometric induction.
    intro k
    exact (hRadiusAndGeometric k).1
  have hGeometricTendsto :
      Tendsto (fun n : ℕ ↦ δ * ρ ^ n) atTop (nhds 0) := by
    -- The geometric majorant converges to zero because `0 ≤ ρ < 1`.
    simpa using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt_one))
  have hTailTendsto : Tendsto M atTop (nhds 0) := by
    -- Squeeze the block maximum between `0` and the vanishing geometric majorant.
    refine squeeze_zero' ?_ ?_ hGeometricTendsto
    · exact Filter.Eventually.of_forall h_nonneg
    · exact Filter.Eventually.of_forall fun n ↦ (hRadiusAndGeometric n).2
  exact ⟨hRadius, hTailTendsto⟩

/-- Helper for Chapter02 Theorem 2.4.3: two reciprocals stay close once both denominators are
uniformly bounded away from `0`. This scalar bridge is the denominator-safe replacement for the
previous repeated `field_simp` work on the live interpolation denominator. -/
lemma abs_inv_sub_inv_le_of_abs_lower
    {J z m η : ℝ}
    (hm_pos : 0 < m)
    (hJ : m ≤ |J|)
    (hz : m ≤ |z|)
    (hη : |z - J| ≤ η) :
    |1 / z - 1 / J| ≤ η / m ^ (2 : ℕ) := by
  have hJ_ne : J ≠ 0 := by
    -- A positive lower bound on `|J|` prevents the frozen denominator from vanishing.
    intro hJ0
    rw [hJ0, abs_zero] at hJ
    linarith
  have hz_ne : z ≠ 0 := by
    -- The same argument applies to the live denominator `z`.
    intro hz0
    rw [hz0, abs_zero] at hz
    linarith
  have hη_nonneg : 0 ≤ η := le_trans (abs_nonneg _) hη
  have hm_nonneg : 0 ≤ m := hm_pos.le
  have hm_sq_pos : 0 < m ^ (2 : ℕ) := by positivity
  have hmul_lower : m ^ (2 : ℕ) ≤ |z| * |J| := by
    -- Multiply the two absolute-value lower bounds to control the denominator product.
    calc
      m ^ (2 : ℕ) = m * m := by ring
      _ ≤ |z| * |J| := by
            exact mul_le_mul hz hJ hm_nonneg (abs_nonneg _)
  calc
    |1 / z - 1 / J| = |(J - z) / (z * J)| := by
      -- Rewrite the reciprocal difference through the standard single-fraction identity.
      have hrewrite : 1 / z - 1 / J = (J - z) / (z * J) := by
        field_simp [hz_ne, hJ_ne]
      simpa using congrArg abs hrewrite
    _ = |z - J| / (|z| * |J|) := by
          rw [abs_div, abs_mul]
          congr 1
          exact abs_sub_comm _ _
    _ ≤ η / (|z| * |J|) := by
          exact div_le_div_of_nonneg_right hη (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ η / m ^ (2 : ℕ) := by
          exact div_le_div_of_nonneg_left hη_nonneg hm_sq_pos hmul_lower

/-- Helper for Chapter02 Theorem 2.4.3: if the three-step block maximum of the absolute error
tends to `0`, then the underlying sequence converges to `αStar`. This keeps the topological
projection separate from the scalar recurrence package. -/
lemma tendsto_of_quadraticInterpolationBlockErrorTendstoZero
    {α : ℕ → ℝ} {αStar : ℝ}
    (hBlock :
      Tendsto
        (fun k : ℕ ↦
          max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|))
        atTop (nhds 0)) :
    Tendsto α atTop (nhds αStar) := by
  have hError :
      Tendsto (fun k : ℕ ↦ |α k - αStar|) atTop (nhds 0) := by
    -- The current error is pointwise dominated by the block maximum, so squeeze applies.
    refine squeeze_zero' ?_ ?_ hBlock
    · exact Filter.Eventually.of_forall fun k ↦ abs_nonneg (α k - αStar)
    · exact Filter.Eventually.of_forall fun k ↦ le_max_left _ _
  -- Reinterpret absolute-error convergence as convergence in the ambient normed-space topology.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hError

/-- Helper for Chapter02 Theorem 2.4.3: a one-step `O(B^2)` estimate on the standard three-point
error block forces the whole block sequence to shrink monotonically; the every-third-block
subsequence then satisfies the scalar quadratic recurrence, so the generated run converges to the
stationary point. -/
lemma quadraticInterpolationTailTendsto_ofMaxSqStepBound
    {α : ℕ → ℝ} {αStar K δ0 : ℝ}
    (hδ0_pos : 0 < δ0)
    (hK_nonneg : 0 ≤ K)
    (hKδ0 : K * δ0 < 1)
    (hinit :
      max |α 0 - αStar| (max |α 1 - αStar| |α 2 - αStar|) < δ0)
    (hstep :
      ∀ k : ℕ,
        let B := max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)
        B < δ0 →
        |α (k + 3) - αStar| ≤ K * B ^ (2 : ℕ)) :
    Tendsto α atTop (nhds αStar) := by
  let B : ℕ → ℝ :=
    fun k ↦ max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)
  have hB_nonneg : ∀ k : ℕ, 0 ≤ B k := by
    -- Each three-point block maximum is nonnegative because it is built from absolute values.
    intro k
    dsimp [B]
    positivity
  have hstep_block :
      ∀ k : ℕ, B k < δ0 → |α (k + 3) - αStar| ≤ K * (B k) ^ (2 : ℕ) := by
    -- Repackage the given one-step estimate so later uses stay in the block-max owner.
    intro k hk
    simpa [B] using hstep k hk
  have hquad_le_self :
      ∀ {x : ℝ}, 0 ≤ x → x < δ0 → K * x ^ (2 : ℕ) ≤ x := by
    intro x hx_nonneg hx_lt
    have hKx_lt : K * x < 1 := by
      have hKx_le : K * x ≤ K * δ0 := by
        exact mul_le_mul_of_nonneg_left (le_of_lt hx_lt) hK_nonneg
      exact lt_of_le_of_lt hKx_le hKδ0
    calc
      K * x ^ (2 : ℕ) = (K * x) * x := by ring
      _ ≤ 1 * x := by
            exact mul_le_mul_of_nonneg_right hKx_lt.le hx_nonneg
      _ = x := by ring
  have hB_step_mono :
      ∀ k : ℕ, B k < δ0 → B (k + 1) ≤ B k := by
    intro k hk
    have hk1 : |α (k + 1) - αStar| ≤ B k := by
      dsimp [B]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hk2 : |α (k + 2) - αStar| ≤ B k := by
      dsimp [B]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hk3 : |α (k + 3) - αStar| ≤ B k := by
      calc
        |α (k + 3) - αStar| ≤ K * (B k) ^ (2 : ℕ) := hstep_block k hk
        _ ≤ B k := hquad_le_self (hB_nonneg k) hk
    -- Once the new third entry is controlled by the previous block maximum, the shifted block is
    -- bounded by the same previous block.
    simpa [B, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (max_le hk1 (max_le hk2 hk3))
  have hB_radius : ∀ k : ℕ, B k < δ0 := by
    -- The monotone block update keeps every later three-point window inside the same radius.
    intro k
    induction k with
    | zero =>
        simpa [B] using hinit
    | succ k hk =>
        exact lt_of_le_of_lt (hB_step_mono k hk) hk
  have hB_mono : ∀ k : ℕ, B (k + 1) ≤ B k := by
    -- Record the one-step monotonicity without carrying the radius hypothesis explicitly.
    intro k
    exact hB_step_mono k (hB_radius k)
  have hB_antitone : Antitone B := by
    -- Iterating the one-step block monotonicity gives a genuine antitone error majorant.
    intro i j hij
    induction hij with
    | refl =>
        exact le_rfl
    | @step j hij ih =>
        exact le_trans (hB_mono j) ih
  have hB_threeStep :
      ∀ k : ℕ, B (k + 3) ≤ K * (B k) ^ (2 : ℕ) := by
    intro k
    have hk : B k < δ0 := hB_radius k
    have hk1 : B (k + 1) < δ0 := hB_radius (k + 1)
    have hk2 : B (k + 2) < δ0 := hB_radius (k + 2)
    have hkm1 : B (k + 1) ≤ B k := hB_mono k
    have hkm2 : B (k + 2) ≤ B k := by
      exact le_trans (hB_mono (k + 1)) hkm1
    have hk3 : |α (k + 3) - αStar| ≤ K * (B k) ^ (2 : ℕ) := hstep_block k hk
    have hk4 : |α (k + 4) - αStar| ≤ K * (B k) ^ (2 : ℕ) := by
      have hsq1 : (B (k + 1)) ^ (2 : ℕ) ≤ (B k) ^ (2 : ℕ) := by
        simpa [pow_two] using
          mul_le_mul hkm1 hkm1 (hB_nonneg (k + 1)) (hB_nonneg k)
      calc
        |α (k + 4) - αStar| ≤ K * (B (k + 1)) ^ (2 : ℕ) := hstep_block (k + 1) hk1
        _ ≤ K * (B k) ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_left hsq1 hK_nonneg
    have hk5 : |α (k + 5) - αStar| ≤ K * (B k) ^ (2 : ℕ) := by
      have hsq2 : (B (k + 2)) ^ (2 : ℕ) ≤ (B k) ^ (2 : ℕ) := by
        simpa [pow_two] using
          mul_le_mul hkm2 hkm2 (hB_nonneg (k + 2)) (hB_nonneg k)
      calc
        |α (k + 5) - αStar| ≤ K * (B (k + 2)) ^ (2 : ℕ) := hstep_block (k + 2) hk2
        _ ≤ K * (B k) ^ (2 : ℕ) := by
              exact mul_le_mul_of_nonneg_left hsq2 hK_nonneg
    -- Applying the same one-step estimate at three consecutive windows closes the every-third
    -- block recurrence.
    simpa [B, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (max_le hk3 (max_le hk4 hk5))
  let M : ℕ → ℝ := fun n ↦ B (3 * n)
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := by
    -- The every-third-block subsequence keeps the same nonnegativity.
    intro n
    exact hB_nonneg (3 * n)
  have hM_zero : M 0 < δ0 := by
    -- The initial block is exactly the given small starting triple.
    simpa [M, B] using hinit
  have hM_rec : ∀ n : ℕ, M (n + 1) ≤ K * (M n) ^ (2 : ℕ) := by
    -- The every-third blocks satisfy the scalar quadratic recurrence from the block theorem.
    intro n
    simpa [M, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hB_threeStep (3 * n)
  have hM_tendsto : Tendsto M atTop (nhds 0) := by
    -- The abstract scalar block theorem now applies directly to the every-third-block majorant.
    exact
      (blockMaxTendstoZero_of_threeStepQuadraticBound
        hM_nonneg hM_zero hδ0_pos hK_nonneg hKδ0 hM_rec).2
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    -- Because `B` is antitone, smallness of the every-third-block subsequence propagates to every
    -- later block.
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    rcases (eventually_atTop.1 (hM_tendsto.eventually (Iio_mem_nhds hε))) with ⟨N, hN⟩
    refine ⟨3 * N, ?_⟩
    intro k hk
    have hBk_le : B k ≤ B (3 * N) := hB_antitone hk
    have hBN_lt : B (3 * N) < ε := by
      simpa [M] using hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nonneg k)]
    exact lt_of_le_of_lt hBk_le hBN_lt
  -- The standard block function is exactly the owner consumed by the existing topological
  -- projection lemma.
  exact tendsto_of_quadraticInterpolationBlockErrorTendstoZero hB_tendsto

/-- Helper for Chapter02 Theorem 2.4.3: the source-facing asymptotic step is an eventual
pairwise-quadratic recurrence for the actual interpolation errors, with a cubic remainder
controlled by the current three-step block maximum. This isolates the remaining scalar
Padovan/plastic closure from the already-proved local basin entry. -/
def HasQuadraticInterpolationTailPairwiseRecurrence (α : ℕ → ℝ) (αStar : ℝ) : Prop :=
  ∃ N : ℕ, ∃ μ L : ℝ,
    0 ≤ L ∧
      ∀ k : ℕ, N ≤ k →
        let e : ℕ → ℝ := fun n ↦ α n - αStar
        let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
        ∃ r : ℝ,
          e (k + 3) =
              μ * (e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k) + r ∧
            |r| ≤ L * (B k) ^ (3 : ℕ)

/-- Helper for Chapter02 Theorem 2.4.3: once a valid local run is known to converge into the
basin, the remaining source-facing work is to derive the actual-error tail recurrence with cubic
remainder control. -/
lemma quadraticInterpolationTailPairwiseRecurrence
    {φ : ℝ → ℝ} {αStar δ m M3 M4 : ℝ} {α : ℕ → ℝ}
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (hδ_pos : 0 < δ)
    (hm_pos : 0 < m)
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4)
    (hvalid : IsValidQuadraticInterpolationRun φ αStar α)
    (hstep :
      ∀ k : ℕ,
        α (k + 3) =
          quadraticInterpolationStep φ (α k) (α (k + 1)) (α (k + 2)))
    (hα_tendsto : Tendsto α atTop (nhds αStar)) :
    HasQuadraticInterpolationTailPairwiseRecurrence α αStar := by
  let J : ℝ := iteratedDeriv 2 φ αStar
  let A : ℝ := J / 2
  let ρ : ℝ := iteratedDeriv 3 φ αStar / 6
  let μ : ℝ := ρ / J
  let L : ℝ := (8 * M4) / m + (6 * |ρ| * M3) / (m ^ (2 : ℕ))
  have hα_mem : αStar ∈ Set.Icc (αStar - δ) (αStar + δ) := by
    -- The basin center belongs to its own symmetric derivative-control interval.
    constructor <;> linarith [hδ_pos]
  have hJ_lower : m ≤ |J| := by
    -- The local curvature lower bound specializes at `αStar`.
    simpa [J] using (hLocalBounds αStar hα_mem).1
  have hJ_ne : J ≠ 0 := by
    -- A positive lower bound on `|J|` rules out a vanishing stationary quadratic coefficient.
    intro hJ
    rw [hJ, abs_zero] at hJ_lower
    linarith
  have hM3_nonneg : 0 ≤ M3 := by
    -- The third-derivative majorant is nonnegative because it bounds an absolute value.
    exact le_trans (abs_nonneg _) (hLocalBounds αStar hα_mem).2.1
  have hM4_nonneg : 0 ≤ M4 := by
    -- The same argument applies to the fourth-derivative majorant.
    exact le_trans (abs_nonneg _) (hLocalBounds αStar hα_mem).2.2
  have hρ_bound : |ρ| ≤ M3 / 6 := by
    -- The stationary cubic coefficient inherits the local third-derivative bound at `αStar`.
    dsimp [ρ]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact div_le_div_of_nonneg_right (hLocalBounds αStar hα_mem).2.1 (by norm_num)
  have hL_nonneg : 0 ≤ L := by
    -- Both cubic-remainder constants are nonnegative.
    dsimp [L]
    positivity
  let ε0 : ℝ := min δ (m / (2 * max M3 1))
  have hε0_pos : 0 < ε0 := by
    -- Shrink the tail once so every active interpolation window lies in the basin and the frozen
    -- cubic denominator stays away from zero.
    dsimp [ε0]
    refine lt_min hδ_pos ?_
    positivity
  have hε0_le_δ : ε0 ≤ δ := by
    -- The chosen tail radius still lies inside the original derivative-control basin.
    dsimp [ε0]
    exact min_le_left _ _
  have hε0_le_small : ε0 ≤ m / (2 * max M3 1) := by
    -- Record the small-denominator side of the tail radius separately for later use.
    dsimp [ε0]
    exact min_le_right _ _
  rcases Metric.tendsto_atTop.1 hα_tendsto ε0 hε0_pos with ⟨N, hN⟩
  refine ⟨N, μ, L, hL_nonneg, ?_⟩
  intro k hk
  let e : ℕ → ℝ := fun n ↦ α n - αStar
  let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
  let a₁ : ℝ := α k
  let a₂ : ℝ := α (k + 1)
  let a₃ : ℝ := α (k + 2)
  let D : ℝ := quadraticInterpolationStepDenominator φ a₁ a₂ a₃
  let pair : ℝ :=
    e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k
  have hwindow :
      α k ≠ α (k + 1) ∧
        α k ≠ α (k + 2) ∧
        α (k + 1) ≠ α (k + 2) ∧
        quadraticInterpolationStepDenominator φ (α k) (α (k + 1)) (α (k + 2)) ≠ 0 :=
    hvalid.windowData
  rcases hwindow with ⟨h12, h13, h23, hD_ne⟩
  have hk0ε : |e k| < ε0 := by
    -- Every node in the late window lies in the chosen small basin.
    simpa [e, Real.dist_eq] using hN k hk
  have hk1ε : |e (k + 1)| < ε0 := by
    -- Shift the same tail estimate forward once.
    simpa [e, Real.dist_eq] using hN (k + 1) (by omega)
  have hk2ε : |e (k + 2)| < ε0 := by
    -- And again for the third active interpolation node.
    simpa [e, Real.dist_eq] using hN (k + 2) (by omega)
  have ha₁ : |a₁ - αStar| < δ := by
    -- The late left node lies inside the derivative-control basin.
    calc
      |a₁ - αStar| = |e k| := by simp [a₁, e]
      _ < ε0 := hk0ε
      _ ≤ δ := hε0_le_δ
  have ha₂ : |a₂ - αStar| < δ := by
    -- The middle late node lies inside the same basin.
    calc
      |a₂ - αStar| = |e (k + 1)| := by simp [a₂, e]
      _ < ε0 := hk1ε
      _ ≤ δ := hε0_le_δ
  have ha₃ : |a₃ - αStar| < δ := by
    -- The right late node does as well.
    calc
      |a₃ - αStar| = |e (k + 2)| := by simp [a₃, e]
      _ < ε0 := hk2ε
      _ ≤ δ := hε0_le_δ
  have hB_nonneg : 0 ≤ B k := by
    -- The current three-point block maximum is nonnegative.
    dsimp [B]
    positivity
  have hk0B : |a₁ - αStar| ≤ B k := by
    -- Each active node error is bounded by the current block maximum.
    dsimp [a₁, B, e]
    exact le_max_left _ _
  have hk1B : |a₂ - αStar| ≤ B k := by
    -- The middle node is the second entry in the same block maximum.
    dsimp [a₂, B, e]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hk2B : |a₃ - αStar| ≤ B k := by
    -- The right node is the third entry of the same block maximum.
    dsimp [a₃, B, e]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hBk_small : B k < m / (2 * max M3 1) := by
    -- The whole late window inherits the small-denominator tail radius.
    have hBk_ltε0 : B k < ε0 := by
      dsimp [B, e]
      exact max_lt_iff.mpr ⟨hk0ε, max_lt_iff.mpr ⟨hk1ε, hk2ε⟩⟩
    exact lt_of_lt_of_le hBk_ltε0 hε0_le_small
  let χ : ℝ → ℝ :=
    fun x ↦ φ αStar + A * (x - αStar) ^ (2 : ℕ) + ρ * (x - αStar) ^ (3 : ℕ)
  let ψ : ℝ → ℝ := φ - χ
  have hχ_smooth : ContDiff ℝ 4 χ := by
    -- The frozen stationary cubic Taylor model is a polynomial in `x`.
    dsimp [χ]
    fun_prop
  have hψ_smooth : ContDiff ℝ 4 ψ := by
    -- Subtracting the frozen cubic model preserves `C⁴` regularity.
    dsimp [ψ]
    exact h_smooth.sub hχ_smooth
  have hψ_third_zero : iteratedDeriv 3 ψ αStar = 0 := by
    -- Route correction: normalize by subtracting the frozen stationary cubic Taylor model first,
    -- so the remaining interpolation-error derivative becomes genuinely cubic in the block size.
    have hsub :
        iteratedDeriv 3 ψ αStar = iteratedDeriv 3 φ αStar - iteratedDeriv 3 χ αStar := by
      dsimp [ψ]
      simpa using
        iteratedDeriv_sub (h_smooth.of_le (by norm_num)).contDiffAt
          (hχ_smooth.of_le (by norm_num)).contDiffAt
    calc
      iteratedDeriv 3 ψ αStar = iteratedDeriv 3 φ αStar - iteratedDeriv 3 χ αStar := hsub
      _ = iteratedDeriv 3 φ αStar - 6 * ρ := by
            rw [show iteratedDeriv 3 χ αStar = 6 * ρ by
                  simpa [χ] using
                    congrArg (fun f : ℝ → ℝ ↦ f αStar)
                      iteratedDerivThree_stationaryCubicTaylorModel]
      _ = 0 := by
            dsimp [ρ]
            field_simp
            ring
  have hψ_fourth_eq (y : ℝ) : iteratedDeriv 4 ψ y = iteratedDeriv 4 φ y := by
    -- The residual shares the same fourth derivative because the frozen cubic model has none.
    have hsub :
        iteratedDeriv 4 ψ y = iteratedDeriv 4 φ y - iteratedDeriv 4 χ y := by
      dsimp [ψ]
      simpa using iteratedDeriv_sub h_smooth.contDiffAt hχ_smooth.contDiffAt
    calc
      iteratedDeriv 4 ψ y = iteratedDeriv 4 φ y - iteratedDeriv 4 χ y := hsub
      _ = iteratedDeriv 4 φ y - 0 := by
            rw [show iteratedDeriv 4 χ y = 0 by
                  simpa [χ] using
                    congrArg (fun f : ℝ → ℝ ↦ f y)
                      iteratedDerivFour_stationaryCubicTaylorModel]
      _ = iteratedDeriv 4 φ y := by ring
  have hψ_fourth_bound :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ), |iteratedDeriv 4 ψ y| ≤ M4 := by
    -- The same local fourth-derivative bound transfers to the residual.
    intro y hy
    rw [hψ_fourth_eq y]
    exact (hLocalBounds y hy).2.2
  have hsum_bound :
      |(a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar)| ≤ 3 * B k := by
    -- The sum of the three centered node errors is controlled by the current block radius.
    calc
      |(a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar)|
          ≤ |(a₁ - αStar) + (a₂ - αStar)| + |a₃ - αStar| := abs_add_le _ _
      _ ≤ |a₁ - αStar| + |a₂ - αStar| + |a₃ - αStar| := by
            gcongr
            exact abs_add_le _ _
      _ ≤ B k + B k + B k := by
            nlinarith [hk0B, hk1B, hk2B]
      _ = 3 * B k := by ring
  have hχdenom_ne :
      quadraticInterpolationStepDenominator χ a₁ a₂ a₃ ≠ 0 := by
    -- The frozen cubic denominator stays away from zero on the same small tail because its
    -- linear perturbation is dominated by the stationary quadratic coefficient.
    have hχdenom_eq :
        quadraticInterpolationStepDenominator χ a₁ a₂ a₃ =
          A + ρ * ((a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar)) := by
      simpa [χ] using
        quadraticInterpolationStepDenominator_of_stationaryCubicModel h12 h13 h23
          (by simp) (by simp) (by simp)
    have hA_lower : m / 2 ≤ |A| := by
      calc
        m / 2 ≤ |J| / 2 := by
              exact div_le_div_of_nonneg_right hJ_lower (by norm_num)
        _ = |A| := by
              simpa [A] using
                (show |J| / 2 = |J / 2| by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hχ_close : |quadraticInterpolationStepDenominator χ a₁ a₂ a₃ - A| < m / 2 := by
      calc
        |quadraticInterpolationStepDenominator χ a₁ a₂ a₃ - A|
            = |ρ * ((a₁ - αStar) + (a₂ - αStar) + (a₃ - αStar))| := by
                rw [hχdenom_eq]
                ring_nf
        _ ≤ |ρ| * (3 * B k) := by
              rw [abs_mul]
              gcongr
        _ ≤ (M3 / 6) * (3 * B k) := by
              gcongr
        _ = (M3 / 2) * B k := by ring
        _ ≤ (max M3 1 / 2) * B k := by
              gcongr
              exact le_max_left _ _
        _ < (max M3 1 / 2) * (m / (2 * max M3 1)) := by
              have hfac_pos : 0 < max M3 1 / 2 := by positivity
              exact mul_lt_mul_of_pos_left hBk_small hfac_pos
        _ = m / 4 := by
              have hmax_ne : max M3 1 ≠ 0 := by positivity
              field_simp [hmax_ne]
              ring
        _ < m / 2 := by linarith
    intro hzero
    have hA_small : |A| < m / 2 := by
      calc
        |A| = |quadraticInterpolationStepDenominator χ a₁ a₂ a₃ - A| := by
                rw [hzero]
                simp
        _ < m / 2 := hχ_close
    linarith
  have hsplit :
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
        ρ * pair +
          deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := by
    -- Split the interpolation-error derivative into its stationary cubic lead and the residual
    -- interpolation error.
    have hsplit0 :=
      DerivError.split_stationaryCubic
        (h_smooth.of_le (by norm_num)) h_stationary h12 h13 h23 hD_ne hχdenom_ne
    have hpair_source :
        ρ *
            ((αStar - a₁) * (αStar - a₂) + (αStar - a₂) * (αStar - a₃) +
              (αStar - a₃) * (αStar - a₁)) =
          ρ * pair := by
      dsimp [a₁, a₂, a₃, e, pair]
      ring
    calc
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
          ρ *
              ((αStar - a₁) * (αStar - a₂) + (αStar - a₂) * (αStar - a₃) +
                (αStar - a₃) * (αStar - a₁)) +
            deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := hsplit0
      _ =
          ρ * pair +
            deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := by
            rw [hpair_source]
  have hresid :
      |deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar|
        ≤ (8 * M4) * (B k) ^ (3 : ℕ) := by
    -- The residual interpolation-error derivative is cubic in the current block radius.
    simpa [a₁, a₂, a₃, B, e, ψ] using
      StepDenominator.quadraticInterpolationDerivError_abs_le_maxCube_ofLocalFourthBound
        h12 h13 h23 hψ_smooth hψ_third_zero ha₁ ha₂ ha₃ hψ_fourth_bound
  have hstep_eq :
      α (k + 3) = quadraticInterpolationStep φ a₁ a₂ a₃ := by
    -- Repackage the generated-step identity at the current late window.
    simpa [a₁, a₂, a₃] using hstep k
  have hderiv_eq :
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
        2 * D * e (k + 3) := by
    -- Rewrite the interpolation-error derivative through the active denominator and the actual
    -- next-step error.
    calc
      deriv (fun x ↦ φ x - quadraticInterpolationInterpolant φ a₁ a₂ a₃ x) αStar =
          -(2 * D * (αStar - quadraticInterpolationStep φ a₁ a₂ a₃)) := by
            simpa [D, a₁, a₂, a₃] using
              deriv_sub_quadraticInterpolationInterpolant_eq_neg_centeredStep
                (h_smooth.of_le (by norm_num)) h_stationary hD_ne
      _ = 2 * D * e (k + 3) := by
            rw [← hstep_eq]
            dsimp [D, e]
            ring
  let defect : ℝ := 2 * D * e (k + 3) - ρ * pair
  have hdefect_eq :
      defect =
        deriv (fun x ↦ ψ x - quadraticInterpolationInterpolant ψ a₁ a₂ a₃ x) αStar := by
    -- Move the cubic lead to the left-hand side so the residual bound can be used directly.
    dsimp [defect]
    linarith [hderiv_eq, hsplit]
  have hdefect :
      |defect| ≤ (8 * M4) * (B k) ^ (3 : ℕ) := by
    -- The normalized derivative defect is exactly the residual interpolation error.
    rw [hdefect_eq]
    exact hresid
  have hpair :
      |pair| ≤ 3 * (B k) ^ (2 : ℕ) := by
    -- The source pairwise quadratic term is controlled by the square of the current block radius.
    have hpair0 :
        |(αStar - a₁) * (αStar - a₂) +
            (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)| ≤
          3 * (max |a₁ - αStar| (max |a₂ - αStar| |a₃ - αStar|)) ^ (2 : ℕ) :=
      quadraticInterpolationPairwiseSum_abs_le_three_mul_maxSq
    have hpair_source :
        ((αStar - a₁) * (αStar - a₂) + (αStar - a₂) * (αStar - a₃) +
            (αStar - a₃) * (αStar - a₁)) = pair := by
      dsimp [a₁, a₂, a₃, e, pair]
      ring
    rw [← hpair_source]
    simpa [a₁, a₂, a₃, B, e] using hpair0
  have hD_abs_lower : m ≤ |2 * D| := by
    -- The local curvature lower bound transfers from the denominator owner to `|2 * D|`.
    have hD_lower : m / 2 ≤ |D| := by
      simpa [D, a₁, a₂, a₃] using
        quadraticInterpolationStepDenominator_abs_lowerBound_ofLocalCurvature
          h12 h13 h23 (h_smooth.of_le (by norm_num)) hLocalBounds ha₁ ha₂ ha₃
    calc
      m = 2 * (m / 2) := by ring
      _ ≤ 2 * |D| := by gcongr
      _ = |2 * D| := by
            simp [abs_mul]
  have hD_pert :
      |2 * D - J| ≤ 2 * M3 * B k := by
    -- The live denominator differs from the stationary quadratic coefficient by only one linear
    -- block-radius perturbation.
    have hpert :
        |D - J / 2| ≤ M3 * B k := by
      simpa [D, J, a₁, a₂, a₃, B, e] using
        StepDenominator.sub_stationaryQuadraticCoeff_abs_le
          h12 h13 h23 h_smooth hLocalBounds ha₁ ha₂ ha₃
    calc
      |2 * D - J| = |2 * (D - J / 2)| := by ring_nf
      _ = 2 * |D - J / 2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (M3 * B k) := by gcongr
      _ = 2 * M3 * B k := by ring
  have htwoD_ne : 2 * D ≠ 0 := by
    -- The denominator lower bound excludes the doubled denominator from vanishing as well.
    intro htwoD
    rw [htwoD, abs_zero] at hD_abs_lower
    linarith
  let r : ℝ := defect / (2 * D) + ρ * pair * (1 / (2 * D) - 1 / J)
  refine ⟨r, ?_, ?_⟩
  · -- Route correction: keep the defect in the denominator-safe form `2 * D * e (k + 3) - ρ * pair`
    -- until the very end, then replace the live reciprocal by the frozen one in a single step.
    have hrewrite :
        μ * pair + r = defect / (2 * D) + ρ * pair / (2 * D) := by
      dsimp [μ, r]
      field_simp [hJ_ne, htwoD_ne]
      ring
    have hdiv :
        e (k + 3) = (defect + ρ * pair) / (2 * D) := by
      -- Divide the defect identity by the nonvanishing denominator before freezing the
      -- reciprocal replacement.
      apply (eq_div_iff htwoD_ne).2
      dsimp [defect]
      ring_nf
    calc
      e (k + 3) = (defect + ρ * pair) / (2 * D) := hdiv
      _ = defect / (2 * D) + ρ * pair / (2 * D) := by
            rw [add_div]
      _ = μ * pair + r := hrewrite.symm
  · have hm_sq_ne : m ^ (2 : ℕ) ≠ 0 := by exact pow_ne_zero _ hm_pos.ne'
    have hBsq_nonneg : 0 ≤ (B k) ^ (2 : ℕ) := by positivity
    have hBcube_nonneg : 0 ≤ (B k) ^ (3 : ℕ) := by positivity
    have hdefect_term :
        |defect / (2 * D)| ≤ ((8 * M4) / m) * (B k) ^ (3 : ℕ) := by
      -- Divide the cubic defect bound by the denominator lower bound once.
      calc
        |defect / (2 * D)| = |defect| / |2 * D| := by rw [abs_div]
        _ ≤ ((8 * M4) * (B k) ^ (3 : ℕ)) / |2 * D| := by
              exact div_le_div_of_nonneg_right hdefect (abs_nonneg _)
        _ ≤ ((8 * M4) * (B k) ^ (3 : ℕ)) / m := by
              have hrecip : |2 * D|⁻¹ ≤ m⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le hm_pos hD_abs_lower
              rw [div_eq_mul_inv, div_eq_mul_inv]
              have hnum_nonneg : 0 ≤ (8 * M4) * (B k) ^ (3 : ℕ) := by positivity
              exact mul_le_mul_of_nonneg_left hrecip hnum_nonneg
        _ = ((8 * M4) / m) * (B k) ^ (3 : ℕ) := by
              field_simp [hm_pos.ne']
    have hrecip :
        |1 / (2 * D) - 1 / J| ≤ (2 * M3 * B k) / m ^ (2 : ℕ) := by
      -- The generic reciprocal perturbation lemma packages the frozen-versus-live denominator
      -- replacement without reopening the full interpolation algebra.
      exact
        abs_inv_sub_inv_le_of_abs_lower hm_pos hJ_lower hD_abs_lower hD_pert
    have hpair_term :
        |ρ * pair * (1 / (2 * D) - 1 / J)| ≤
          ((6 * |ρ| * M3) / m ^ (2 : ℕ)) * (B k) ^ (3 : ℕ) := by
      -- Combine the quadratic pair bound with the linear reciprocal perturbation to recover a
      -- cubic block-radius remainder.
      calc
        |ρ * pair * (1 / (2 * D) - 1 / J)|
            = |ρ| * |pair| * |1 / (2 * D) - 1 / J| := by
                rw [abs_mul, abs_mul]
        _ ≤ |ρ| * (3 * (B k) ^ (2 : ℕ)) * ((2 * M3 * B k) / m ^ (2 : ℕ)) := by
              gcongr
        _ = ((6 * |ρ| * M3) / m ^ (2 : ℕ)) * (B k) ^ (3 : ℕ) := by
              field_simp [hm_sq_ne]
              ring_nf
    -- The explicit remainder is the sum of the divided defect and the reciprocal-correction
    -- term, so the two cubic bounds add directly.
    calc
      |r| ≤ |defect / (2 * D)| + |ρ * pair * (1 / (2 * D) - 1 / J)| := by
            dsimp [r]
            exact abs_add_le _ _
      _ ≤ ((8 * M4) / m) * (B k) ^ (3 : ℕ) +
            ((6 * |ρ| * M3) / m ^ (2 : ℕ)) * (B k) ^ (3 : ℕ) := by
              exact add_le_add hdefect_term hpair_term
      _ = L * (B k) ^ (3 : ℕ) := by
            dsimp [L]
            ring_nf

/-- Helper for Chapter02 Theorem 2.4.3: if a tail of the generated run already lands at
`αStar` one step ahead, then both requested asymptotic fields are immediate with limit `β = 0`. -/
lemma quadraticInterpolationTailEventuallyHitRateConsequences
    {α : ℕ → ℝ} {αStar : ℝ}
    (hnext : ∀ᶠ k in atTop, α (k + 1) = αStar) :
    R[quadraticInterpolationRRateOrder] α αStar < 1 ∧
      ∃ β : ℝ, Tendsto (qErrorRatio α αStar quadraticInterpolationOrder) atTop (nhds β) := by
  have hconst : α =ᶠ[atTop] fun _ ↦ αStar :=
    eventuallyEq_const_of_eventually_next_eq hnext
  have hRateZero :
      R[quadraticInterpolationRRateOrder] α αStar = 0 :=
    rRate_eq_zero_of_eventuallyEq_const quadraticInterpolationRRateOrder hconst
  refine ⟨?_, 0, ?_⟩
  · -- The eventually constant tail has zero `R`-rate, hence certainly satisfies the strict
    -- source-facing bound `< 1`.
    simp [hRateZero]
  · -- The same eventually constant tail forces the order-`quadraticInterpolationOrder`
    -- `Q`-ratio to vanish identically.
    exact tendsto_qErrorRatio_zero_of_eventually_next_eq hnext

/-- Helper for Chapter02 Theorem 2.4.3: ordinary convergence `α k → αStar` already forces the
standard three-point block error
`max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)` to tend to `0`. -/
lemma quadraticInterpolationBlockErrorTendstoZero_of_tendsto
    {α : ℕ → ℝ} {αStar : ℝ}
    (hα_tendsto : Tendsto α atTop (nhds αStar)) :
    Tendsto
      (fun k : ℕ ↦
        max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|))
      atTop
      (nhds 0) := by
  have herror :
      Tendsto (fun k : ℕ ↦ |α k - αStar|) atTop (nhds 0) := by
    -- Convert convergence to `αStar` into convergence of the scalar absolute errors.
    have hsub_tendsto :
        Tendsto (fun k : ℕ ↦ α k - αStar) atTop (nhds (αStar - αStar)) := by
      exact hα_tendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ αStar) atTop (nhds αStar))
    simpa using hsub_tendsto.abs
  have herror₁ :
      Tendsto (fun k : ℕ ↦ |α (k + 1) - αStar|) atTop (nhds 0) := by
    -- Shift the same absolute-error convergence forward once.
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 herror
  have herror₂ :
      Tendsto (fun k : ℕ ↦ |α (k + 2) - αStar|) atTop (nhds 0) := by
    -- And once more for the third entry in the active interpolation block.
    exact (Filter.tendsto_add_atTop_iff_nat 2).2 herror
  -- The block maximum is built from continuous `max` operations on the three tail errors.
  simpa using herror.max (herror₁.max herror₂)

/-- Helper for Chapter02 Theorem 2.4.3: the standard three-point block error is a nonnegative
scalar majorant for the actual absolute error sequence. This is the transport interface needed
whenever a tail rate is first proved for the block sequence and then transferred back to the run.
-/
lemma quadraticInterpolationBlockError_isNonnegMajorant
    {α : ℕ → ℝ} {αStar : ℝ} :
    IsNonnegErrorMajorant α αStar
      (fun k : ℕ ↦
        max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)) := by
  constructor
  · -- Each block maximum is nonnegative because it is built from absolute values.
    intro k
    positivity
  · -- The current absolute error is the left entry of the same three-point maximum.
    intro k
    calc
      ‖α k - αStar‖ = |α k - αStar| := by rw [Real.norm_eq_abs]
      _ ≤ max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|) :=
        le_max_left _ _

/-- Helper for Chapter02 Theorem 2.4.3: the source tail pairwise recurrence immediately yields
an eventual quadratic bound on the next error in terms of the current three-point block maximum.
This isolates the denominator-free scalar frontier already justified by the interpolation algebra
from the still-missing Padovan/plastic asymptotic closure. -/
lemma tailBlockQuadraticBoundOfTailPairwiseRecurrence
    {α : ℕ → ℝ} {αStar : ℝ}
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hTailRec : HasQuadraticInterpolationTailPairwiseRecurrence α αStar) :
    ∃ N : ℕ, ∃ C : ℝ,
      0 ≤ C ∧
        ∀ k : ℕ, N ≤ k →
          let e : ℕ → ℝ := fun n ↦ α n - αStar
          let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
          |e (k + 3)| ≤ C * (B k) ^ (2 : ℕ) := by
  rcases hTailRec with ⟨N₀, μ, L, hL_nonneg, hrec⟩
  let e : ℕ → ℝ := fun n ↦ α n - αStar
  let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    -- Repackage ordinary convergence once so later tail-smallness facts can be read on `B`.
    simpa [B, e] using quadraticInterpolationBlockErrorTendstoZero_of_tendsto hα_tendsto
  rcases Metric.tendsto_atTop.1 hB_tendsto 1 zero_lt_one with ⟨N₁, hN₁⟩
  let N : ℕ := max N₀ N₁
  let C : ℝ := 3 * |μ| + L
  refine ⟨N, C, ?_⟩
  refine ⟨by
    -- The quadratic tail constant is the sum of the pairwise-product and cubic-remainder bounds.
    dsimp [C]
    positivity, ?_⟩
  intro k hk
  have hk₀ : N₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk₁ : N₁ ≤ k := le_trans (le_max_right _ _) hk
  rcases hrec k hk₀ with ⟨r, hstep, hr⟩
  have hBk_nonneg : 0 ≤ B k := by
    -- The block maximum is nonnegative because it is built from absolute values.
    dsimp [B]
    positivity
  have hBk_lt_one : B k < 1 := by
    -- Past `N₁`, the whole active three-point error block lies inside the unit ball.
    have hdist : dist (B k) 0 < 1 := hN₁ k hk₁
    simpa [Real.dist_eq, abs_of_nonneg hBk_nonneg] using hdist
  have hpair :
      |e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k|
        ≤ 3 * (B k) ^ (2 : ℕ) := by
    -- The source pairwise quadratic term is controlled by the square of the current block size.
    have hpair0 :
        |(αStar - α k) * (αStar - α (k + 1)) +
            (αStar - α (k + 1)) * (αStar - α (k + 2)) +
            (αStar - α (k + 2)) * (αStar - α k)| ≤
          3 * (max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)) ^ (2 : ℕ) :=
      quadraticInterpolationPairwiseSum_abs_le_three_mul_maxSq
    have hpair_source :
        (αStar - α k) * (αStar - α (k + 1)) +
            (αStar - α (k + 1)) * (αStar - α (k + 2)) +
            (αStar - α (k + 2)) * (αStar - α k) =
          e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k := by
      dsimp [e]
      ring
    rw [← hpair_source]
    simpa [B, e] using hpair0
  have hcube_le_sq : (B k) ^ (3 : ℕ) ≤ (B k) ^ (2 : ℕ) := by
    -- Once `B k < 1`, the cubic remainder is absorbed into the quadratic block scale.
    calc
      (B k) ^ (3 : ℕ) = (B k) ^ (2 : ℕ) * B k := by ring
      _ ≤ (B k) ^ (2 : ℕ) * 1 := by
            exact mul_le_mul_of_nonneg_left hBk_lt_one.le (sq_nonneg _)
      _ = (B k) ^ (2 : ℕ) := by ring
  calc
    |e (k + 3)| =
        |μ * (e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k) + r| := by
          simpa [e] using congrArg abs hstep
    _ ≤ |μ * (e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k)| + |r| := by
          exact abs_add_le _ _
    _ =
        |μ| * |e k * e (k + 1) + e (k + 1) * e (k + 2) + e (k + 2) * e k| + |r| := by
          rw [abs_mul]
    _ ≤ |μ| * (3 * (B k) ^ (2 : ℕ)) + L * (B k) ^ (3 : ℕ) := by
          gcongr
    _ ≤ |μ| * (3 * (B k) ^ (2 : ℕ)) + L * (B k) ^ (2 : ℕ) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcube_le_sq hL_nonneg)
    _ = C * (B k) ^ (2 : ℕ) := by
          dsimp [C]
          ring

/-- Helper for Chapter02 Theorem 2.4.3: the coarse tail quadratic bound already forces the
standard three-point block error
`max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)` to become eventually
nonincreasing. This isolates the remaining blocker to the missing
order-`quadraticInterpolationOrder`
normalization, rather than basic tail monotonicity of the error blocks. -/
lemma quadraticInterpolationBlockError_eventually_antitone_ofTailPairwiseRecurrence
    {α : ℕ → ℝ} {αStar : ℝ}
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hTailRec : HasQuadraticInterpolationTailPairwiseRecurrence α αStar) :
    ∃ N : ℕ,
      ∀ k : ℕ, N ≤ k →
        let e : ℕ → ℝ := fun n ↦ α n - αStar
        let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
        B (k + 1) ≤ B k := by
  rcases tailBlockQuadraticBoundOfTailPairwiseRecurrence hα_tendsto hTailRec with
    ⟨N₀, C, hC_nonneg, hbound⟩
  let e : ℕ → ℝ := fun n ↦ α n - αStar
  let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    -- Reuse the existing block-error convergence owner so the monotonic tail proof only has to
    -- enforce one smallness threshold.
    simpa [B, e] using quadraticInterpolationBlockErrorTendstoZero_of_tendsto hα_tendsto
  let δ : ℝ := 1 / max C 1
  have hδ_pos : 0 < δ := by
    -- The smallness threshold is positive because `max C 1 ≥ 1`.
    dsimp [δ]
    positivity
  rcases Metric.tendsto_atTop.1 hB_tendsto δ hδ_pos with ⟨N₁, hN₁⟩
  refine ⟨max N₀ N₁, ?_⟩
  intro k hk
  have hk₀ : N₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk₁ : N₁ ≤ k := le_trans (le_max_right _ _) hk
  have hBk_nonneg : 0 ≤ B k := by
    -- The block maximum is built from absolute values.
    dsimp [B]
    positivity
  have hBk_small : B k < δ := by
    -- Past `N₁`, the whole block lies inside the chosen smallness threshold.
    have hdist : dist (B k) 0 < δ := hN₁ k hk₁
    simpa [Real.dist_eq, abs_of_nonneg hBk_nonneg, δ] using hdist
  have hk3_le : |e (k + 3)| ≤ B k := by
    -- The coarse tail quadratic bound makes the new error no larger than the previous block once
    -- the block lies inside the threshold `1 / max C 1`.
    have hquad : |e (k + 3)| ≤ C * (B k) ^ (2 : ℕ) := hbound k hk₀
    have hscale : C * B k ≤ 1 := by
      calc
        C * B k ≤ max C 1 * B k := by
              exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBk_nonneg
        _ ≤ max C 1 * δ := by
              exact mul_le_mul_of_nonneg_left hBk_small.le (by positivity)
        _ = 1 := by
              dsimp [δ]
              field_simp [show max C 1 ≠ 0 by positivity]
    calc
      |e (k + 3)| ≤ C * (B k) ^ (2 : ℕ) := hquad
      _ = (C * B k) * B k := by ring
      _ ≤ 1 * B k := by
            exact mul_le_mul_of_nonneg_right hscale hBk_nonneg
      _ = B k := by ring
  -- The first two entries of the next block are already inside the previous block, and the new
  -- third entry is controlled by the quadratic tail bound above.
  dsimp [B, e]
  refine max_le_iff.mpr ?_
  constructor
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · refine max_le_iff.mpr ?_
    constructor
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · simpa [B, e, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hk3_le

/-- Helper for Chapter02 Theorem 2.4.3: the coarse tail pairwise recurrence also gives an
eventual three-step quadratic recurrence for the standard block error itself. This packages the
already-proved block-control frontier in a single scalar owner for later rate arguments. -/
lemma quadraticInterpolationBlockError_threeStepQuadraticBound_ofTailPairwiseRecurrence
    {α : ℕ → ℝ} {αStar : ℝ}
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hTailRec : HasQuadraticInterpolationTailPairwiseRecurrence α αStar) :
    ∃ N : ℕ, ∃ C : ℝ,
      0 ≤ C ∧
        ∀ k : ℕ, N ≤ k →
          let e : ℕ → ℝ := fun n ↦ α n - αStar
          let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
          B (k + 3) ≤ C * (B k) ^ (2 : ℕ) := by
  rcases tailBlockQuadraticBoundOfTailPairwiseRecurrence hα_tendsto hTailRec with
    ⟨N₀, C, hC_nonneg, hbound⟩
  rcases quadraticInterpolationBlockError_eventually_antitone_ofTailPairwiseRecurrence
      hα_tendsto hTailRec with
    ⟨N₁, hmono⟩
  let N : ℕ := max N₀ N₁
  let e : ℕ → ℝ := fun n ↦ α n - αStar
  let B : ℕ → ℝ := fun n ↦ max |e n| (max |e (n + 1)| |e (n + 2)|)
  have hB_nonneg : ∀ k : ℕ, 0 ≤ B k := by
    -- The block maximum is nonnegative because it is a maximum of absolute values.
    intro k
    dsimp [B]
    positivity
  refine ⟨N, C, hC_nonneg, ?_⟩
  intro k hk
  have hk₀ : N₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk₁ : N₁ ≤ k := le_trans (le_max_right _ _) hk
  have hmono₁ : B (k + 1) ≤ B k := by
    -- The eventual antitone block bound already controls the next shifted window.
    simpa [B, e] using hmono k hk₁
  have hk₁_succ : N₁ ≤ k + 1 := le_trans hk₁ (Nat.le_succ k)
  have hmono₂' : B (k + 2) ≤ B (k + 1) := by
    -- Apply the same antitone bound one index later.
    simpa [B, e, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hmono (k + 1) hk₁_succ
  have hmono₂ : B (k + 2) ≤ B k := le_trans hmono₂' hmono₁
  have hk₀_succ : N₀ ≤ k + 1 := le_trans hk₀ (Nat.le_succ k)
  have hk₀_succ_succ : N₀ ≤ k + 2 := le_trans hk₀ (by omega)
  have hk3 :
      |e (k + 3)| ≤ C * (B k) ^ (2 : ℕ) := hbound k hk₀
  have hk4 :
      |e (k + 4)| ≤ C * (B k) ^ (2 : ℕ) := by
    have hk4_base : |e (k + 4)| ≤ C * (B (k + 1)) ^ (2 : ℕ) := by
      simpa [e, B, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        hbound (k + 1) hk₀_succ
    have hsq : (B (k + 1)) ^ (2 : ℕ) ≤ (B k) ^ (2 : ℕ) := by
      simpa [pow_two] using
        mul_le_mul hmono₁ hmono₁ (hB_nonneg (k + 1)) (hB_nonneg k)
    calc
      |e (k + 4)| ≤ C * (B (k + 1)) ^ (2 : ℕ) := hk4_base
      _ ≤ C * (B k) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_left hsq hC_nonneg
  have hk5 :
      |e (k + 5)| ≤ C * (B k) ^ (2 : ℕ) := by
    have hk5_base : |e (k + 5)| ≤ C * (B (k + 2)) ^ (2 : ℕ) := by
      simpa [e, B, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        hbound (k + 2) hk₀_succ_succ
    have hsq : (B (k + 2)) ^ (2 : ℕ) ≤ (B k) ^ (2 : ℕ) := by
      simpa [pow_two] using
        mul_le_mul hmono₂ hmono₂ (hB_nonneg (k + 2)) (hB_nonneg k)
    calc
      |e (k + 5)| ≤ C * (B (k + 2)) ^ (2 : ℕ) := hk5_base
      _ ≤ C * (B k) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_left hsq hC_nonneg
  -- The shifted three-point block is the maximum of the three bounded future errors.
  dsimp [B, e]
  refine max_le_iff.mpr ?_
  constructor
  · exact hk3
  · refine max_le_iff.mpr ?_
    exact ⟨hk4, hk5⟩

#check @_root_.rRate_nonneg_of_tendsto
example {x : ℕ → ℝ} {xStar : ℝ} (p : RRateOrder)
    (hxTendsto : Tendsto x atTop (nhds xStar)) :
    0 ≤ R[p] x xStar := by
  apply _root_.rRate_nonneg_of_tendsto <;> assumption

/-- Helper for Chapter02 Theorem 2.4.3: the Padovan exponent sequence records the scalar
majorant recursion `q (n + 3) = q (n + 1) + q n` with initial values `1, 1, 1`. -/
private def quadraticInterpolationPadovanExponent : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => quadraticInterpolationPadovanExponent (n + 1) + quadraticInterpolationPadovanExponent n

/-- Helper for Chapter02 Theorem 2.4.3: successive Padovan exponents are nondecreasing. This is
the monotonicity input that lets the scalar envelope compare every later factor to the smallest
current exponent. -/
private lemma quadraticInterpolationPadovanExponent_le_succ (n : ℕ) :
    quadraticInterpolationPadovanExponent n ≤ quadraticInterpolationPadovanExponent (n + 1) := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
      -- The first two Padovan exponents are both `1`.
      simp [quadraticInterpolationPadovanExponent]
  | succ n =>
      cases n with
      | zero =>
          -- The second and third Padovan exponents are also both `1`.
          simp [quadraticInterpolationPadovanExponent]
      | succ n =>
          cases n with
          | zero =>
              -- The first nontrivial step is `1 ≤ 2`.
              simp [quadraticInterpolationPadovanExponent]
          | succ m =>
              have hm :
                  quadraticInterpolationPadovanExponent m ≤
                    quadraticInterpolationPadovanExponent (m + 1) :=
                ih m (by omega)
              have hm1 :
                  quadraticInterpolationPadovanExponent (m + 1) ≤
                    quadraticInterpolationPadovanExponent (m + 2) :=
                ih (m + 1) (by omega)
              have hm2 :
                  quadraticInterpolationPadovanExponent m ≤
                    quadraticInterpolationPadovanExponent (m + 2) :=
                le_trans hm hm1
              -- Shift the recursive identity one step and use the already-known two-step growth.
              calc
                quadraticInterpolationPadovanExponent (m + 3)
                    = quadraticInterpolationPadovanExponent (m + 1) +
                        quadraticInterpolationPadovanExponent m := by
                          simp [quadraticInterpolationPadovanExponent, Nat.add_comm]
                _ ≤ quadraticInterpolationPadovanExponent (m + 1) +
                      quadraticInterpolationPadovanExponent (m + 2) := by
                        gcongr
                _ = quadraticInterpolationPadovanExponent (m + 4) := by
                      simp [quadraticInterpolationPadovanExponent, Nat.add_left_comm, Nat.add_comm]

/-- Helper for Chapter02 Theorem 2.4.3: each Padovan exponent grows by at most a factor of `2`
from one index to the next. This is the exact inequality needed to absorb the cubic tail term. -/
private lemma quadraticInterpolationPadovanExponent_succ_le_two_mul (n : ℕ) :
    quadraticInterpolationPadovanExponent (n + 1) ≤
      2 * quadraticInterpolationPadovanExponent n := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
      -- The first step is `1 ≤ 2`.
      simp [quadraticInterpolationPadovanExponent]
  | succ n =>
      cases n with
      | zero =>
          -- The second step is again `1 ≤ 2`.
          simp [quadraticInterpolationPadovanExponent]
      | succ n =>
          cases n with
          | zero =>
              -- The third step is `2 ≤ 2`.
              simp [quadraticInterpolationPadovanExponent]
          | succ m =>
              have hm :
                  quadraticInterpolationPadovanExponent (m + 1) ≤
                    2 * quadraticInterpolationPadovanExponent m :=
                ih m (by omega)
              have hm1 :
                  quadraticInterpolationPadovanExponent (m + 2) ≤
                    2 * quadraticInterpolationPadovanExponent (m + 1) :=
                ih (m + 1) (by omega)
              -- Apply the same recursive decomposition and bound each summand separately.
              calc
                quadraticInterpolationPadovanExponent (m + 4)
                    = quadraticInterpolationPadovanExponent (m + 2) +
                        quadraticInterpolationPadovanExponent (m + 1) := by
                          simp [quadraticInterpolationPadovanExponent,
                            Nat.add_left_comm, Nat.add_comm]
                _ ≤ 2 * quadraticInterpolationPadovanExponent (m + 1) +
                      2 * quadraticInterpolationPadovanExponent m := by
                        exact add_le_add hm1 hm
                _ ≤ 2 *
                      (quadraticInterpolationPadovanExponent (m + 1) +
                        quadraticInterpolationPadovanExponent m) := by
                      omega
                _ = 2 * quadraticInterpolationPadovanExponent (m + 3) := by
                      simp [quadraticInterpolationPadovanExponent, Nat.add_comm]

/-- Helper for Chapter02 Theorem 2.4.3: every power of `1 / 64` stays below `1`. This fixed-base
estimate is the scalar input used to reverse exponent inequalities in the Padovan envelope. -/
private lemma oneDivSixtyFour_pow_le_one (n : ℕ) :
    ((1 / 64 : ℝ) ^ n) ≤ 1 := by
  induction n with
  | zero =>
      -- The zeroth power is exactly `1`.
      simp
  | succ n ih =>
      -- Multiply the induction bound by the base `1 / 64 ≤ 1`.
      calc
        ((1 / 64 : ℝ) ^ (n + 1)) = ((1 / 64 : ℝ) ^ n) * (1 / 64 : ℝ) := by
              rw [pow_succ]
        _ ≤ 1 * 1 := by
              gcongr
              norm_num
        _ = 1 := by ring

/-- Helper for Chapter02 Theorem 2.4.3: because `1 / 64 ∈ (0, 1)`, its natural powers are
antitone in the exponent. -/
private lemma oneDivSixtyFour_pow_antitone {m n : ℕ} (hmn : m ≤ n) :
    ((1 / 64 : ℝ) ^ n) ≤ ((1 / 64 : ℝ) ^ m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  -- Split off the extra factor and bound that factor by `1`.
  calc
    ((1 / 64 : ℝ) ^ (m + r)) = ((1 / 64 : ℝ) ^ m) * ((1 / 64 : ℝ) ^ r) := by
          rw [pow_add]
    _ ≤ ((1 / 64 : ℝ) ^ m) * 1 := by
          gcongr
          exact oneDivSixtyFour_pow_le_one r
    _ = ((1 / 64 : ℝ) ^ m) := by ring

/-- Helper for Chapter02 Theorem 2.4.3: one Padovan step of the normalized recurrence is
absorbed by the fixed scalar choice `δ = 1 / 64`. The pairwise quadratic terms contribute one
extra factor of `δ`, and the cubic tail contributes at least two. -/
private lemma quadraticInterpolationPadovanPowerEnvelopeStep
    (n : ℕ) {a b c : ℝ}
    (ha_nonneg : 0 ≤ a) (hb_nonneg : 0 ≤ b) (hc_nonneg : 0 ≤ c)
    (ha : a ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent n + 1))
    (hb : b ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (n + 1) + 1))
    (hc : c ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (n + 2) + 1)) :
    a * b + b * c + c * a + (a + b + c) ^ (3 : ℕ) ≤
      (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (n + 3) + 1) := by
  let δ : ℝ := (1 / 64 : ℝ)
  let q : ℕ → ℕ := quadraticInterpolationPadovanExponent
  have hq01 : q n ≤ q (n + 1) := quadraticInterpolationPadovanExponent_le_succ n
  have hq12 : q (n + 1) ≤ q (n + 2) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      quadraticInterpolationPadovanExponent_le_succ (n + 1)
  have hq02 : q n ≤ q (n + 2) := le_trans hq01 hq12
  have hq13 : q (n + 3) = q (n + 1) + q n := by
    simp [q, quadraticInterpolationPadovanExponent, Nat.add_comm]
  have hq_le_two : q (n + 1) ≤ 2 * q n := quadraticInterpolationPadovanExponent_succ_le_two_mul n
  have hab :
      a * b ≤ δ ^ (q (n + 3) + 2) := by
    -- The direct `a*b` term matches the Padovan exponent exactly, up to one extra factor `δ`.
    calc
      a * b ≤ (δ ^ (q n + 1)) * (δ ^ (q (n + 1) + 1)) := by
            gcongr
      _ = δ ^ (q (n + 3) + 2) := by
            rw [← pow_add]
            congr 1
            rw [hq13]
            omega
  have hbc :
      b * c ≤ δ ^ (q (n + 3) + 2) := by
    have hExp :
        q (n + 3) + 2 ≤ q (n + 1) + q (n + 2) + 2 := by
      rw [hq13]
      omega
    -- Monotonicity of the Padovan exponents lets the larger-index quadratic term pay the same
    -- extra factor `δ`.
    calc
      b * c ≤ (δ ^ (q (n + 1) + 1)) * (δ ^ (q (n + 2) + 1)) := by
            gcongr
      _ = δ ^ (q (n + 1) + q (n + 2) + 2) := by
            rw [← pow_add]
            congr 1
            omega
      _ ≤ δ ^ (q (n + 3) + 2) := by
            exact oneDivSixtyFour_pow_antitone hExp
  have hca :
      c * a ≤ δ ^ (q (n + 3) + 2) := by
    have hExp :
        q (n + 3) + 2 ≤ q (n + 2) + q n + 2 := by
      rw [hq13]
      omega
    -- The same argument handles `c*a` after swapping the two monotone Padovan exponents.
    calc
      c * a ≤ (δ ^ (q (n + 2) + 1)) * (δ ^ (q n + 1)) := by
            gcongr
      _ = δ ^ (q (n + 2) + q n + 2) := by
            rw [← pow_add]
            congr 1
            omega
      _ ≤ δ ^ (q (n + 3) + 2) := by
            exact oneDivSixtyFour_pow_antitone hExp
  have hb_small : b ≤ δ ^ (q n + 1) := by
    have hExp : q n + 1 ≤ q (n + 1) + 1 := by omega
    exact le_trans hb (oneDivSixtyFour_pow_antitone hExp)
  have hc_small : c ≤ δ ^ (q n + 1) := by
    have hExp : q n + 1 ≤ q (n + 2) + 1 := by omega
    exact le_trans hc (oneDivSixtyFour_pow_antitone hExp)
  have hsum :
      a + b + c ≤ 3 * δ ^ (q n + 1) := by
    -- Every term is controlled by the same smallest Padovan exponent once monotonicity is used.
    nlinarith [ha, hb_small, hc_small]
  have hcube :
      (a + b + c) ^ (3 : ℕ) ≤ 27 * δ ^ (q (n + 3) + 3) := by
    have hsum_nonneg : 0 ≤ a + b + c := by positivity
    have hPowStep :
        (a + b + c) ^ (3 : ℕ) ≤ (3 * δ ^ (q n + 1)) ^ (3 : ℕ) := by
      exact pow_le_pow_left₀ hsum_nonneg hsum 3
    have hExp :
        q (n + 3) + 3 ≤ 3 * (q n + 1) := by
      rw [hq13]
      omega
    -- The cubic term pays an additional `δ²` because `q (n + 1) ≤ 2 q n`.
    calc
      (a + b + c) ^ (3 : ℕ) ≤ (3 * δ ^ (q n + 1)) ^ (3 : ℕ) := hPowStep
      _ = 27 * δ ^ (3 * (q n + 1)) := by
            rw [pow_mul]
            ring
      _ ≤ 27 * δ ^ (q (n + 3) + 3) := by
            exact mul_le_mul_of_nonneg_left (oneDivSixtyFour_pow_antitone hExp) (by positivity)
  have hPairSum :
      a * b + b * c + c * a ≤ 3 * δ ^ (q (n + 3) + 2) := by
    -- All three quadratic products share the same `δ^(q(n+3)+2)` envelope.
    nlinarith [hab, hbc, hca]
  have hCoeff :
      (3 : ℝ) * δ + 27 * δ ^ (2 : ℕ) ≤ 1 := by
    -- The fixed choice `δ = 1 / 64` makes the scalar absorption strict.
    norm_num [δ]
  -- Combine the quadratic and cubic contributions and factor out the target Padovan power.
  calc
    a * b + b * c + c * a + (a + b + c) ^ (3 : ℕ)
        ≤ 3 * δ ^ (q (n + 3) + 2) + 27 * δ ^ (q (n + 3) + 3) := by
              nlinarith [hPairSum, hcube]
    _ = ((3 : ℝ) * δ + 27 * δ ^ (2 : ℕ)) * δ ^ (q (n + 3) + 1) := by
          rw [show q (n + 3) + 2 = (q (n + 3) + 1) + 1 by omega,
            show q (n + 3) + 3 = (q (n + 3) + 1) + 2 by omega, pow_add, pow_add]
          ring
    _ ≤ 1 * δ ^ (q (n + 3) + 1) := by
          exact mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = δ ^ (q (n + 3) + 1) := by ring

/-- Helper for Chapter02 Theorem 2.4.3: the Padovan step lemma propagates the normalized
three-step recurrence to a global envelope `u (n + 2) ≤ (1 / 64)^(q n + 1)`. -/
private lemma quadraticInterpolationPadovanPowerEnvelope_ofNormalizedTailRecurrence
    {u : ℕ → ℝ}
    (hu_nonneg : ∀ n : ℕ, 0 ≤ u n)
    (hu_zero : u 0 ≤ Real.rpow ((1 / 64 : ℝ)) 2)
    (hu_one : u 1 ≤ Real.rpow ((1 / 64 : ℝ)) 2)
    (hu_two : u 2 ≤ Real.rpow ((1 / 64 : ℝ)) 2)
    (hrec :
      ∀ n : ℕ,
        u (n + 3) ≤
          u n * u (n + 1) + u (n + 1) * u (n + 2) + u (n + 2) * u n +
            (u n + u (n + 1) + u (n + 2)) ^ (3 : ℕ)) :
    ∀ n : ℕ, u (n + 2) ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent n + 1) := by
  have hu_zero' : u 0 ≤ (1 / 64 : ℝ) ^ (2 : ℕ) := by
    -- Normalize the bootstrap bound from `Real.rpow` to the ordinary square once.
    simpa [Real.rpow_natCast] using hu_zero
  have hu_one' : u 1 ≤ (1 / 64 : ℝ) ^ (2 : ℕ) := by
    -- The same normalization applies to the second bootstrap value.
    simpa [Real.rpow_natCast] using hu_one
  have hu_two' : u 2 ≤ (1 / 64 : ℝ) ^ (2 : ℕ) := by
    -- And likewise to the third bootstrap value.
    simpa [Real.rpow_natCast] using hu_two
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
      -- The theorem starts at `u 2`, which is one of the given bootstrap bounds.
      simpa [quadraticInterpolationPadovanExponent] using hu_two'
  | succ n =>
      cases n with
      | zero =>
          -- Route correction: `u 3` is produced by the first recurrence step, then relaxed from
          -- the stronger `δ^3` bound to the target `δ^2`.
          have hstep :
              u 3 ≤
                u 0 * u 1 + u 1 * u 2 + u 2 * u 0 + (u 0 + u 1 + u 2) ^ (3 : ℕ) := by
            simpa using hrec 0
          have hbound3 :
              u 3 ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (0 + 3) + 1) := by
            exact
              le_trans hstep <|
                quadraticInterpolationPadovanPowerEnvelopeStep 0
                  (hu_nonneg 0) (hu_nonneg 1) (hu_nonneg 2)
                  hu_zero' hu_one' hu_two'
          have hRelax :
              (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (0 + 3) + 1) ≤
                (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent 1 + 1) := by
            exact oneDivSixtyFour_pow_antitone (by simp [quadraticInterpolationPadovanExponent])
          exact le_trans hbound3 hRelax
      | succ n =>
          cases n with
          | zero =>
              -- The third target `u 4` is generated from the shifted triple `u 1,u 2,u 3`.
              have hstep3 :
                  u 3 ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (0 + 3) + 1) := by
                have hstep :
                    u 3 ≤
                      u 0 * u 1 + u 1 * u 2 + u 2 * u 0 + (u 0 + u 1 + u 2) ^ (3 : ℕ) := by
                  simpa using hrec 0
                exact
                  le_trans hstep <|
                    quadraticInterpolationPadovanPowerEnvelopeStep 0
                      (hu_nonneg 0) (hu_nonneg 1) (hu_nonneg 2)
                      hu_zero' hu_one' hu_two'
              have hstep :
                  u 4 ≤
                    u 1 * u 2 + u 2 * u 3 + u 3 * u 1 + (u 1 + u 2 + u 3) ^ (3 : ℕ) := by
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec 1
              have hbound4 :
                  u 4 ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (0 + 3) + 1) := by
                exact
                  le_trans hstep <|
                    quadraticInterpolationPadovanPowerEnvelopeStep 0
                      (hu_nonneg 1) (hu_nonneg 2) (hu_nonneg 3)
                      hu_one' hu_two'
                      (le_trans hstep3 <|
                        oneDivSixtyFour_pow_antitone
                          (by simp [quadraticInterpolationPadovanExponent]))
              have hRelax :
                  (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (0 + 3) + 1) ≤
                    (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent 2 + 1) := by
                exact oneDivSixtyFour_pow_antitone (by simp [quadraticInterpolationPadovanExponent])
              exact le_trans hbound4 hRelax
          | succ m =>
              have hm : u (m + 2) ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent m + 1) :=
                ih m (by omega)
              have hm1 :
                  u (m + 3) ≤
                    (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (m + 1) + 1) := by
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                  ih (m + 1) (by omega)
              have hm2 :
                  u (m + 4) ≤
                    (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (m + 2) + 1) := by
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                  ih (m + 2) (by omega)
              -- Apply the scalar step lemma to the three already-controlled consecutive values.
              calc
                u (m + 5)
                    ≤ u (m + 2) * u (m + 3) + u (m + 3) * u (m + 4) +
                        u (m + 4) * u (m + 2) +
                        (u (m + 2) + u (m + 3) + u (m + 4)) ^ (3 : ℕ) := by
                          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec (m + 2)
                _ ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (m + 3) + 1) := by
                      exact
                        quadraticInterpolationPadovanPowerEnvelopeStep m
                          (hu_nonneg (m + 2)) (hu_nonneg (m + 3)) (hu_nonneg (m + 4))
                          hm hm1 hm2

/-- Helper for Chapter02 Theorem 2.4.3: the Padovan majorant dominates the plastic-order power
after a two-index shift. This is the scalar comparison needed to extract one fixed positive lower
bound on the eventual root exponent. -/
private lemma quadraticInterpolationPadovanExponent_ge_orderPowShift (n : ℕ) :
    (quadraticInterpolationOrder : ℝ) ^ n ≤
      (quadraticInterpolationPadovanExponent (n + 2) : ℝ) := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero =>
      -- The shifted Padovan exponent starts at `1`, matching `p^0`.
      simp [quadraticInterpolationPadovanExponent]
  | succ n =>
      cases n with
      | zero =>
          -- The next shifted Padovan exponent is `2`, and `p < 2`.
          have hp_lt_two : quadraticInterpolationOrder < 2 := quadraticInterpolationOrder_lt_two
          simp [quadraticInterpolationPadovanExponent]
          linarith
      | succ n =>
          cases n with
          | zero =>
              -- The third base case uses the already-proved bound `p² - 1 < 1`.
              have hp_sq_lt_two :
                  quadraticInterpolationOrder ^ (2 : ℕ) < 2 := by
                nlinarith [quadraticInterpolationOrder_sq_sub_one_lt_one]
              simp [quadraticInterpolationPadovanExponent]
              linarith
          | succ m =>
              have hm :
                  (quadraticInterpolationOrder : ℝ) ^ m ≤
                    (quadraticInterpolationPadovanExponent (m + 2) : ℝ) :=
                ih m (by omega)
              have hm1 :
                  (quadraticInterpolationOrder : ℝ) ^ (m + 1) ≤
                    (quadraticInterpolationPadovanExponent (m + 3) : ℝ) := by
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                  ih (m + 1) (by omega)
              have hpow_step :
                  (quadraticInterpolationOrder : ℝ) ^ (m + 3) =
                    quadraticInterpolationOrder ^ (m + 1) +
                      quadraticInterpolationOrder ^ m := by
                -- Multiply the cubic root identity `p^3 = p + 1` by `p^m`.
                calc
                  (quadraticInterpolationOrder : ℝ) ^ (m + 3)
                      = quadraticInterpolationOrder ^ m *
                          quadraticInterpolationOrder ^ (3 : ℕ) := by
                            rw [show m + 3 = m + (3 : ℕ) by omega, pow_add]
                  _ = quadraticInterpolationOrder ^ m * (quadraticInterpolationOrder + 1) := by
                        rw [quadraticInterpolationOrder_isRoot]
                  _ = quadraticInterpolationOrder ^ (m + 1) +
                        quadraticInterpolationOrder ^ m := by
                        rw [pow_succ', mul_add]
                        ring
              have hPadovan_step :
                  (quadraticInterpolationPadovanExponent (m + 5) : ℝ) =
                    quadraticInterpolationPadovanExponent (m + 3) +
                      quadraticInterpolationPadovanExponent (m + 2) := by
                simp [quadraticInterpolationPadovanExponent, Nat.add_comm, add_assoc]
              -- The Padovan recursion closes the same two-step scalar inequality.
              calc
                (quadraticInterpolationOrder : ℝ) ^ (m + 3)
                    = quadraticInterpolationOrder ^ (m + 1) +
                        quadraticInterpolationOrder ^ m := hpow_step
                _ ≤ quadraticInterpolationPadovanExponent (m + 3) +
                      quadraticInterpolationPadovanExponent (m + 2) := by
                        exact add_le_add hm1 hm
                _ = quadraticInterpolationPadovanExponent (m + 5) := by
                      simpa using hPadovan_step.symm

/-- Helper for Chapter02 Theorem 2.4.3: because the plastic order is strictly larger than `1`,
its `R`-rate exponents always use the higher-order branch `1 / p^(k+1)`. -/
private lemma quadraticInterpolationRRateExponent_eq (k : ℕ) :
    rRateExponent quadraticInterpolationRRateOrder k =
      ((quadraticInterpolationOrder : ℝ) ^ (k + 1 : ℕ))⁻¹ := by
  have hp_ne_one :
      ((quadraticInterpolationRRateOrder : RRateOrder) : ℝ) ≠ 1 := by
    simpa [quadraticInterpolationRRateOrder, RRateOrder.ofGtOne] using
      quadraticInterpolationOrder_one_lt.ne'
  rw [rRateExponent_eq, if_neg hp_ne_one, one_div]
  rfl

/-- Helper for Chapter02 Theorem 2.4.3: the plastic-order `R`-rate exponents factor across a
finite index shift by one fixed outer exponent. This is the exact transport identity used when a
strict tail bound is moved back across a finite prefix. -/
private lemma quadraticInterpolationRRateExponent_add (N m : ℕ) :
    rRateExponent quadraticInterpolationRRateOrder (N + m) =
      rRateExponent quadraticInterpolationRRateOrder m *
        (((quadraticInterpolationOrder : ℝ) ^ N)⁻¹) := by
  have hp_pos : 0 < quadraticInterpolationOrder := by
    linarith [quadraticInterpolationOrder_one_lt]
  -- Expand the higher-order `R` exponent formula and factor off the fixed `N`-shifted power.
  calc
    rRateExponent quadraticInterpolationRRateOrder (N + m)
        = ((quadraticInterpolationOrder : ℝ) ^ (N + m + 1 : ℕ))⁻¹ := by
              rw [quadraticInterpolationRRateExponent_eq]
    _ = ((((quadraticInterpolationOrder : ℝ) ^ N) *
          ((quadraticInterpolationOrder : ℝ) ^ (m + 1 : ℕ)))⁻¹) := by
          rw [show N + m + 1 = N + (m + 1) by omega, pow_add]
    _ = (((quadraticInterpolationOrder : ℝ) ^ (m + 1 : ℕ))⁻¹) *
          (((quadraticInterpolationOrder : ℝ) ^ N)⁻¹) := by
          rw [mul_inv_rev]
    _ = rRateExponent quadraticInterpolationRRateOrder m *
          (((quadraticInterpolationOrder : ℝ) ^ N)⁻¹) := by
          rw [quadraticInterpolationRRateExponent_eq]

/-- Helper for Chapter02 Theorem 2.4.3: a normalized nonnegative tail satisfying the textbook
three-step quadratic recurrence already has strict `R`-rate below `1` at the plastic order. -/
lemma quadraticInterpolationRootBound_lt_one_ofNormalizedTailRecurrence
    {u : ℕ → ℝ}
    (hu_nonneg : ∀ n : ℕ, 0 ≤ u n)
    (hu_zero : u 0 ≤ Real.rpow ((1 / 64 : ℝ)) 2)
    (hu_one : u 1 ≤ Real.rpow ((1 / 64 : ℝ)) 2)
    (hu_two : u 2 ≤ Real.rpow ((1 / 64 : ℝ)) 2)
    (hrec :
      ∀ n : ℕ,
        u (n + 3) ≤
          u n * u (n + 1) + u (n + 1) * u (n + 2) + u (n + 2) * u n +
            (u n + u (n + 1) + u (n + 2)) ^ (3 : ℕ)) :
    R[quadraticInterpolationRRateOrder] u 0 < 1 := by
  let p : ℝ := quadraticInterpolationOrder
  let root : ℕ → ℝ :=
    fun k ↦ Real.rpow (‖u k - 0‖) (rRateExponent quadraticInterpolationRRateOrder k)
  let c : ℝ := Real.rpow ((1 / 64 : ℝ)) ((p ^ (5 : ℕ))⁻¹)
  have hp_pos : 0 < p := by
    dsimp [p]
    linarith [quadraticInterpolationOrder_one_lt]
  have hp_ne_one :
      ((quadraticInterpolationRRateOrder : RRateOrder) : ℝ) ≠ 1 := by
    simpa [quadraticInterpolationRRateOrder, RRateOrder.ofGtOne, p] using
      quadraticInterpolationOrder_one_lt.ne'
  have hEnvelope :
      ∀ n : ℕ, u (n + 2) ≤ (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent n + 1) :=
    quadraticInterpolationPadovanPowerEnvelope_ofNormalizedTailRecurrence
      hu_nonneg hu_zero hu_one hu_two hrec
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact Real.rpow_nonneg (by norm_num : 0 ≤ (1 / 64 : ℝ)) _
  have hc_lt_one : c < 1 := by
    -- The fixed eventual root bound is strictly inside the unit interval.
    dsimp [c, p]
    have hExp_pos : 0 < ((quadraticInterpolationOrder : ℝ) ^ (5 : ℕ))⁻¹ := by
      positivity
    exact Real.rpow_lt_one (by norm_num : 0 ≤ (1 / 64 : ℝ)) (by norm_num) hExp_pos
  have hroot_tail : ∀ᶠ k in atTop, root k ≤ c := by
    -- Start the bound at index `4`, where the Padovan envelope and the shifted comparison align.
    refine Filter.eventually_atTop.2 ⟨4, ?_⟩
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hBase :
        u (m + 4) ≤
          (1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (m + 2) + 1) := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hEnvelope (m + 2)
    have hqLower :
        p ^ m ≤ (quadraticInterpolationPadovanExponent (m + 2) : ℝ) := by
      simpa [p] using quadraticInterpolationPadovanExponent_ge_orderPowShift m
    have hExp_nonneg :
        0 ≤ rRateExponent quadraticInterpolationRRateOrder (m + 4) :=
      rRateExponent_nonneg quadraticInterpolationRRateOrder (m + 4)
    have hExp_eq :
        rRateExponent quadraticInterpolationRRateOrder (m + 4) =
          (p ^ (m + 5 : ℕ))⁻¹ := by
      simpa [p] using quadraticInterpolationRRateExponent_eq (m + 4)
    have hMoving_cancel :
        p ^ m * (p ^ (m + 5 : ℕ))⁻¹ = (p ^ (5 : ℕ))⁻¹ := by
      -- Cancel the moving `p^m` factor against the matching part of the shifted denominator.
      calc
        p ^ m * (p ^ (m + 5 : ℕ))⁻¹ = p ^ m / p ^ (m + 5 : ℕ) := by
              rw [div_eq_mul_inv]
        _ = 1 / p ^ (5 : ℕ) := by
              rw [show m + 5 = m + (5 : ℕ) by omega, pow_add]
              field_simp [pow_ne_zero _ hp_pos.ne']
        _ = (p ^ (5 : ℕ))⁻¹ := by rw [one_div]
    have hExponentLower :
        (p ^ (5 : ℕ))⁻¹ ≤
          ((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
            rRateExponent quadraticInterpolationRRateOrder (m + 4) := by
      have hqMul :
          p ^ m * rRateExponent quadraticInterpolationRRateOrder (m + 4) ≤
            (quadraticInterpolationPadovanExponent (m + 2) : ℝ) *
              rRateExponent quadraticInterpolationRRateOrder (m + 4) := by
        gcongr
      calc
        (p ^ (5 : ℕ))⁻¹ = p ^ m * rRateExponent quadraticInterpolationRRateOrder (m + 4) := by
              rw [hExp_eq]
              exact hMoving_cancel.symm
        _ ≤ (quadraticInterpolationPadovanExponent (m + 2) : ℝ) *
              rRateExponent quadraticInterpolationRRateOrder (m + 4) := hqMul
        _ ≤ ((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
              rRateExponent quadraticInterpolationRRateOrder (m + 4) := by
              have hq_step :
                  (quadraticInterpolationPadovanExponent (m + 2) : ℝ) ≤
                    ((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) := by
                norm_num
              nlinarith [hq_step, hExp_nonneg]
    have hExtra_nonneg :
        0 ≤
          (((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
              rRateExponent quadraticInterpolationRRateOrder (m + 4) -
            (p ^ (5 : ℕ))⁻¹) := by
      linarith [hExponentLower]
    -- Compare the root at index `m + 4` with the fixed constant `c`.
    calc
      root (4 + m)
          = Real.rpow (u (m + 4)) (rRateExponent quadraticInterpolationRRateOrder (m + 4)) := by
              simp [root, Nat.add_comm, abs_of_nonneg, hu_nonneg (m + 4)]
      _ ≤
          Real.rpow
            ((1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (m + 2) + 1))
            (rRateExponent quadraticInterpolationRRateOrder (m + 4)) := by
              exact Real.rpow_le_rpow (hu_nonneg (m + 4)) hBase hExp_nonneg
      _ =
          Real.rpow (1 / 64 : ℝ)
            ((((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
                rRateExponent quadraticInterpolationRRateOrder (m + 4))) := by
              have hpow_nat :
                  ((1 / 64 : ℝ) ^ (quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ)) =
                    Real.rpow (1 / 64 : ℝ)
                      (((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ)) := by
                symm
                exact
                  Real.rpow_natCast (1 / 64 : ℝ)
                    (quadraticInterpolationPadovanExponent (m + 2) + 1)
              rw [hpow_nat]
              have hmul :
                  Real.rpow (1 / 64 : ℝ)
                    ((((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
                      rRateExponent quadraticInterpolationRRateOrder (m + 4))) =
                    Real.rpow
                      (Real.rpow (1 / 64 : ℝ)
                        (((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ)))
                      (rRateExponent quadraticInterpolationRRateOrder (m + 4)) := by
                simpa using
                  (Real.rpow_mul (by norm_num : 0 ≤ (1 / 64 : ℝ))
                    (((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ))
                    (rRateExponent quadraticInterpolationRRateOrder (m + 4)))
              exact hmul.symm
      _ =
          c * Real.rpow (1 / 64 : ℝ)
            ((((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
                rRateExponent quadraticInterpolationRRateOrder (m + 4)) -
              (p ^ (5 : ℕ))⁻¹) := by
                let extra : ℝ :=
                  (((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
                      rRateExponent quadraticInterpolationRRateOrder (m + 4)) -
                    (p ^ (5 : ℕ))⁻¹
                have hsplit :
                    (p ^ (5 : ℕ))⁻¹ + extra =
                      (((quadraticInterpolationPadovanExponent (m + 2) + 1 : ℕ) : ℝ) *
                        rRateExponent quadraticInterpolationRRateOrder (m + 4)) := by
                  dsimp [extra]
                  ring
                dsimp [c]
                rw [← hsplit, Real.rpow_add (by norm_num : 0 < (1 / 64 : ℝ))]
                simp [extra]
      _ ≤ c * 1 := by
            gcongr
            exact Real.rpow_le_one (by norm_num : 0 ≤ (1 / 64 : ℝ)) (by norm_num) hExtra_nonneg
      _ = c := by ring
  have hCobounded :
      Filter.IsCoboundedUnder (fun a b : ℝ ↦ a ≤ b) atTop root := by
    change
      ∃ b : ℝ,
        ∀ a : ℝ, (∀ᶠ k in atTop, root k ≤ a) → b ≤ a
    refine ⟨0, ?_⟩
    intro a ha
    rcases ha.exists with ⟨k, hk⟩
    exact le_trans (show 0 ≤ root k by
      dsimp [root]
      exact Real.rpow_nonneg (abs_nonneg _) _) hk
  have hBounded :
      Filter.IsBoundedUnder (fun a b : ℝ ↦ a ≤ b) atTop root := ⟨c, hroot_tail⟩
  have hRateLe :
      R[quadraticInterpolationRRateOrder] u 0 ≤ c := by
    -- The eventual constant root bound transfers directly to the textbook limsup definition.
    rw [rRate_eq_limsup]
    refine (limsup_le_iff hCobounded hBounded).2 ?_
    intro y hy
    filter_upwards [hroot_tail] with k hk
    exact lt_of_le_of_lt hk hy
  exact lt_of_le_of_lt hRateLe hc_lt_one

/-- Helper for Chapter02 Theorem 2.4.3: removing a finite prefix preserves the strict
`R`-rate bound, because the shifted root sequence differs only by one fixed outer `rpow`. -/
lemma rRate_lt_one_of_tailShift
    {α : ℕ → ℝ} {αStar : ℝ} {N : ℕ}
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hTail : R[quadraticInterpolationRRateOrder] (fun n : ℕ ↦ α (N + n)) αStar < 1) :
    R[quadraticInterpolationRRateOrder] α αStar < 1 := by
  let β : ℕ → ℝ := fun n ↦ α (N + n)
  let p : ℝ := quadraticInterpolationOrder
  let shiftedRoot : ℕ → ℝ :=
    fun n ↦ Real.rpow (‖β n - αStar‖) (rRateExponent quadraticInterpolationRRateOrder n)
  let fullRoot : ℕ → ℝ :=
    fun n ↦ Real.rpow (‖α n - αStar‖) (rRateExponent quadraticInterpolationRRateOrder n)
  have hp_pos : 0 < p := by
    dsimp [p]
    linarith [quadraticInterpolationOrder_one_lt]
  have hβ_tendsto : Tendsto β atTop (nhds αStar) := by
    -- The shifted tail still converges to the same limit.
    have hshift := hα_tendsto.comp (Filter.tendsto_add_atTop_nat N)
    change Tendsto (fun n : ℕ ↦ α (n + N)) atTop (nhds αStar) at hshift
    simpa [β, Nat.add_comm] using hshift
  have hβNorm :
      Tendsto (fun n : ℕ ↦ ‖β n - αStar‖) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hβ_tendsto
    exact hβ_tendsto
  have hshiftBound :
      Filter.IsBoundedUnder (fun a b : ℝ ↦ a ≤ b) atTop shiftedRoot := by
    change
      ∃ b : ℝ, ∀ᶠ n in atTop, shiftedRoot n ≤ b
    refine ⟨1, ?_⟩
    have hltOne : ∀ᶠ n in atTop, ‖β n - αStar‖ < 1 :=
      hβNorm.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hltOne] with n hn
    exact
      Real.rpow_le_one (norm_nonneg _) hn.le
        (rRateExponent_nonneg quadraticInterpolationRRateOrder n)
  have hmax_lt : max 0 (R[quadraticInterpolationRRateOrder] β αStar) < 1 := by
    exact max_lt_iff.mpr ⟨zero_lt_one, by simpa [β] using hTail⟩
  obtain ⟨c, hc_left, hc_lt_one⟩ := exists_between hmax_lt
  have hc_pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc_left
  have hTail_lt_c : R[quadraticInterpolationRRateOrder] β αStar < c := by
    exact lt_of_le_of_lt (le_max_right _ _) hc_left
  have hshiftLimsup :
      Filter.limsup shiftedRoot atTop < c := by
    simpa [shiftedRoot, β, rRate_eq_limsup] using hTail_lt_c
  have hshiftEvent : ∀ᶠ n in atTop, shiftedRoot n < c :=
    eventually_lt_of_limsup_lt hshiftLimsup hshiftBound
  rcases Filter.eventually_atTop.1 hshiftEvent with ⟨M, hM⟩
  let outerExp : ℝ := ((p ^ N)⁻¹)
  let c' : ℝ := Real.rpow c outerExp
  have hOuter_pos : 0 < outerExp := by
    dsimp [outerExp]
    positivity
  have hc'_nonneg : 0 ≤ c' := by
    dsimp [c']
    exact Real.rpow_nonneg hc_pos.le _
  have hc'_lt_one : c' < 1 := by
    -- Raising a constant `c ∈ (0, 1)` to the fixed positive outer exponent keeps it below `1`.
    dsimp [c']
    exact Real.rpow_lt_one hc_pos.le hc_lt_one hOuter_pos
  have hfull_tail : ∀ᶠ n in atTop, fullRoot n ≤ c' := by
    -- Rewrite every sufficiently late full root as one fixed outer `rpow` of the shifted root.
    refine Filter.eventually_atTop.2 ⟨N + M, ?_⟩
    intro n hn
    have hNn : N ≤ n := le_trans (Nat.le_add_right N M) hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
    have hMm : M ≤ m := by
      have : N + M ≤ N + m := by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hn
      omega
    have hshiftm : shiftedRoot m < c := hM m hMm
    calc
      fullRoot (N + m)
          = Real.rpow (‖β m - αStar‖)
              (rRateExponent quadraticInterpolationRRateOrder m * outerExp) := by
                simp [fullRoot, β, quadraticInterpolationRRateExponent_add, outerExp, p]
      _ = Real.rpow (shiftedRoot m) outerExp := by
            simpa [shiftedRoot] using
              (Real.rpow_mul (norm_nonneg (β m - αStar))
                (rRateExponent quadraticInterpolationRRateOrder m) outerExp)
      _ ≤ Real.rpow c outerExp := by
            exact
              Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
                (le_of_lt hshiftm) hOuter_pos.le
      _ = c' := by rfl
  have hCobounded :
      Filter.IsCoboundedUnder (fun a b : ℝ ↦ a ≤ b) atTop fullRoot := by
    change
      ∃ b : ℝ,
        ∀ a : ℝ, (∀ᶠ n in atTop, fullRoot n ≤ a) → b ≤ a
    refine ⟨0, ?_⟩
    intro a ha
    rcases ha.exists with ⟨n, hn⟩
    exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) hn
  have hBounded :
      Filter.IsBoundedUnder (fun a b : ℝ ↦ a ≤ b) atTop fullRoot := ⟨c', hfull_tail⟩
  have hRateLe :
      R[quadraticInterpolationRRateOrder] α αStar ≤ c' := by
    -- The finite-prefix transport now closes by the same limsup pattern as the shifted tail.
    rw [rRate_eq_limsup]
    refine (limsup_le_iff hCobounded hBounded).2 ?_
    intro y hy
    filter_upwards [hfull_tail] with n hn
    exact lt_of_le_of_lt hn hy
  exact lt_of_le_of_lt hRateLe hc'_lt_one

/-- Helper for Chapter02 Theorem 2.4.3: the tail pairwise recurrence is the correct owner
boundary for the plastic-order closure. The stabilized frontier is a direct scalar `R`-rate
closure on a shifted/scaled absolute-error tail, followed by finite-prefix removal. -/
lemma quadraticInterpolationRRate_lt_one_ofTailPairwiseRecurrence
    {α : ℕ → ℝ} {αStar : ℝ}
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hTailRec : HasQuadraticInterpolationTailPairwiseRecurrence α αStar) :
    R[quadraticInterpolationRRateOrder] α αStar < 1 := by
  rcases hTailRec with ⟨N₀, μ, L, hL_nonneg, hrec⟩
  let K : ℝ := max 1 (max |μ| L)
  let N : ℕ := max N₀
    (Classical.choose (Metric.tendsto_atTop.1 hα_tendsto (1 / (4096 * K)) (by positivity)))
  let β : ℕ → ℝ := fun n ↦ α (N + n)
  let u : ℕ → ℝ := fun n ↦ K * |β n - αStar|
  have hK_pos : 0 < K := by
    -- The normalization scale is positive because it dominates `1`.
    dsimp [K]
    positivity
  have hK_nonneg : 0 ≤ K := hK_pos.le
  have hK_ge_one : 1 ≤ K := by
    -- The same scale also dominates the absolute-error majorant coefficient.
    dsimp [K]
    exact le_max_left _ _
  have hK_ge_mu : |μ| ≤ K := by
    -- `K` was chosen to dominate the quadratic coefficient in the tail recurrence.
    dsimp [K]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_le_Ksq : L ≤ K ^ (2 : ℕ) := by
    -- And it dominates the cubic remainder coefficient after squaring.
    have hL_le_K : L ≤ K := by
      dsimp [K]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hK_le_Ksq : K ≤ K ^ (2 : ℕ) := by
      nlinarith [hK_ge_one]
    exact le_trans hL_le_K hK_le_Ksq
  have hsmallTail :=
    Classical.choose_spec (Metric.tendsto_atTop.1 hα_tendsto (1 / (4096 * K)) (by positivity))
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := by
    -- The normalized majorant is a positive scale times an absolute value.
    intro n
    dsimp [u]
    positivity
  have hu_small (j : ℕ) :
      u j ≤ Real.rpow ((1 / 64 : ℝ)) 2 := by
    -- The shifted tail starts deep enough in the convergence region to satisfy the bootstrap
    -- envelope on every initial index we use.
    have hNj :
        Classical.choose (Metric.tendsto_atTop.1 hα_tendsto (1 / (4096 * K)) (by positivity)) ≤
          N + j := by
      exact le_trans (le_max_right _ _) (Nat.le_add_right _ _)
    have hdist : dist (α (N + j)) αStar < 1 / (4096 * K) := hsmallTail (N + j) hNj
    have hnorm : |α (N + j) - αStar| < 1 / (4096 * K) := by
      simpa [Real.dist_eq, abs_sub_comm] using hdist
    calc
      u j = K * |α (N + j) - αStar| := by simp [u, β]
      _ ≤ K * (1 / (4096 * K)) := by exact mul_le_mul_of_nonneg_left hnorm.le hK_nonneg
      _ = Real.rpow ((1 / 64 : ℝ)) 2 := by
            field_simp [hK_pos.ne']
            norm_num
  have hu_rec :
      ∀ n : ℕ,
        u (n + 3) ≤
          u n * u (n + 1) + u (n + 1) * u (n + 2) + u (n + 2) * u n +
            (u n + u (n + 1) + u (n + 2)) ^ (3 : ℕ) := by
    -- Route correction: work directly with the shifted/scaled absolute-error tail and turn the
    -- run-level pairwise recurrence into the scalar Padovan envelope recurrence.
    intro n
    have hNN0 : N₀ ≤ N + n := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
    rcases hrec (N + n) hNN0 with ⟨r, hrEq, hrBound⟩
    let x₀ : ℝ := α (N + n) - αStar
    let x₁ : ℝ := α (N + n + 1) - αStar
    let x₂ : ℝ := α (N + n + 2) - αStar
    let B : ℝ := max |x₀| (max |x₁| |x₂|)
    have hu0 : u n = K * |x₀| := by
      simp [u, β, x₀]
    have hu1 : u (n + 1) = K * |x₁| := by
      simp [u, β, x₁, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    have hu2 : u (n + 2) = K * |x₂| := by
      simp [u, β, x₂, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    have hpairSumAbs :
        |x₀ * x₁ + x₁ * x₂ + x₂ * x₀| ≤
          |x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀| := by
      calc
        |x₀ * x₁ + x₁ * x₂ + x₂ * x₀| ≤ |x₀ * x₁ + x₁ * x₂| + |x₂ * x₀| := by
              simpa [add_assoc] using abs_add_le (x₀ * x₁ + x₁ * x₂) (x₂ * x₀)
        _ ≤ (|x₀ * x₁| + |x₁ * x₂|) + |x₂ * x₀| := by
              exact add_le_add (abs_add_le (x₀ * x₁) (x₁ * x₂)) le_rfl
        _ = |x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀| := by
              rw [abs_mul, abs_mul, abs_mul]
    have hstep_abs :
        |α (N + n + 3) - αStar| ≤
          |μ| * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|) + L * B ^ (3 : ℕ) := by
      -- First isolate the absolute-value version of the source recurrence.
      have hrEq' :
          α (N + n + 3) - αStar =
            μ * (x₀ * x₁ + x₁ * x₂ + x₂ * x₀) + r := by
        dsimp [x₀, x₁, x₂] at *
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrEq
      calc
        |α (N + n + 3) - αStar|
            = |μ * (x₀ * x₁ + x₁ * x₂ + x₂ * x₀) + r| := by rw [hrEq']
        _ ≤ |μ * (x₀ * x₁ + x₁ * x₂ + x₂ * x₀)| + |r| := abs_add_le _ _
        _ ≤ |μ| * (|x₀ * x₁ + x₁ * x₂ + x₂ * x₀|) + L * B ^ (3 : ℕ) := by
              rw [abs_mul]
              gcongr
        _ ≤ |μ| * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|) + L * B ^ (3 : ℕ) := by
              exact add_le_add (mul_le_mul_of_nonneg_left hpairSumAbs (abs_nonneg μ)) le_rfl
    have hpair :
        K *
          (|μ| * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|)) ≤
          u n * u (n + 1) + u (n + 1) * u (n + 2) + u (n + 2) * u n := by
      -- The scaled quadratic part matches the pairwise products of the normalized tail.
      have hcoeff : K * |μ| ≤ K * K := by
        exact mul_le_mul_of_nonneg_left hK_ge_mu hK_nonneg
      have hsum_nonneg :
          0 ≤ |x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀| := by
        positivity
      calc
        K *
            (|μ| * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|))
            = (K * |μ|) * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|) := by
                  ring
        _ ≤ (K * K) * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|) := by
              exact mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
        _ = (K * |x₀|) * (K * |x₁|) + (K * |x₁|) * (K * |x₂|) + (K * |x₂|) * (K * |x₀|) := by
              ring
        _ = u n * u (n + 1) + u (n + 1) * u (n + 2) + u (n + 2) * u n := by
              rw [← hu0, ← hu1, ← hu2]
    have hsum_abs :
        K * B ≤ u n + u (n + 1) + u (n + 2) := by
      -- The block max is controlled by the sum of the three normalized magnitudes.
      have hB_le :
          B ≤ |x₀| + |x₁| + |x₂| := by
        have hx0_le : |x₀| ≤ |x₀| + |x₁| + |x₂| := by
          nlinarith [abs_nonneg x₁, abs_nonneg x₂]
        have hx1_le : |x₁| ≤ |x₀| + |x₁| + |x₂| := by
          nlinarith [abs_nonneg x₀, abs_nonneg x₂]
        have hx2_le : |x₂| ≤ |x₀| + |x₁| + |x₂| := by
          nlinarith [abs_nonneg x₀, abs_nonneg x₁]
        dsimp [B]
        refine max_le_iff.mpr ?_
        exact ⟨hx0_le, max_le_iff.mpr ⟨hx1_le, hx2_le⟩⟩
      calc
        K * B ≤ K * (|x₀| + |x₁| + |x₂|) := by
              exact mul_le_mul_of_nonneg_left hB_le hK_nonneg
        _ = K * |x₀| + K * |x₁| + K * |x₂| := by
              ring
        _ = u n + u (n + 1) + u (n + 2) := by
              rw [hu0, hu1, hu2]
    have hcube :
        K * (L * B ^ (3 : ℕ)) ≤ (u n + u (n + 1) + u (n + 2)) ^ (3 : ℕ) := by
      -- The cubic remainder is absorbed into the normalized cubic sum.
      have hKL : K * L ≤ K ^ (3 : ℕ) := by
        have hK_mul : K * L ≤ K * K ^ (2 : ℕ) := by
          exact mul_le_mul_of_nonneg_left hL_le_Ksq hK_nonneg
        simpa [pow_succ'] using hK_mul
      calc
        K * (L * B ^ (3 : ℕ)) = (K * L) * B ^ (3 : ℕ) := by
              ring
        _ ≤ K ^ (3 : ℕ) * B ^ (3 : ℕ) := by
              exact mul_le_mul_of_nonneg_right hKL (show 0 ≤ B ^ (3 : ℕ) by positivity)
        _ = (K * B) ^ (3 : ℕ) := by ring
        _ ≤ (u n + u (n + 1) + u (n + 2)) ^ (3 : ℕ) := by
              exact pow_le_pow_left₀ (by positivity) hsum_abs 3
    calc
      u (n + 3) = K * |α (N + n + 3) - αStar| := by
            simp [u, β, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ K * (|μ| * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|) + L * B ^ (3 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left hstep_abs hK_nonneg
      _ = K * (|μ| * (|x₀| * |x₁| + |x₁| * |x₂| + |x₂| * |x₀|)) + K * (L * B ^ (3 : ℕ)) := by
            ring
      _ ≤
          u n * u (n + 1) + u (n + 1) * u (n + 2) + u (n + 2) * u n +
            (u n + u (n + 1) + u (n + 2)) ^ (3 : ℕ) := by
              exact add_le_add hpair hcube
  have hu_rate :
      R[quadraticInterpolationRRateOrder] u 0 < 1 := by
    -- The scalar helper closes the plastic-order root estimate for the normalized tail.
    exact
      quadraticInterpolationRootBound_lt_one_ofNormalizedTailRecurrence
        hu_nonneg (hu_small 0) (hu_small 1) (hu_small 2) hu_rec
  have hu_tendsto : Tendsto u atTop (nhds 0) := by
    -- The normalized tail still converges to `0`.
    have htail' : Tendsto (fun n : ℕ ↦ α (n + N)) atTop (nhds αStar) := by
      have hshift := hα_tendsto.comp (Filter.tendsto_add_atTop_nat N)
      change Tendsto (fun n : ℕ ↦ α (n + N)) atTop (nhds αStar) at hshift
      exact hshift
    have htail : Tendsto β atTop (nhds αStar) := by
      simpa [β, Nat.add_comm] using htail'
    have herr :
        Tendsto (fun n : ℕ ↦ |β n - αStar|) atTop (nhds 0) := by
      have hsub :
          Tendsto (fun n : ℕ ↦ β n - αStar) atTop (nhds (αStar - αStar)) := by
        exact htail.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ αStar) atTop (nhds αStar))
      simpa using hsub.abs
    simpa [u] using tendsto_const_nhds.mul herr
  have hβ_rate :
      R[quadraticInterpolationRRateOrder] β αStar < 1 := by
    -- Transfer the scalar tail rate to the actual shifted run through the majorant interface.
    have hMajorant : IsNonnegErrorMajorant β αStar u := by
      constructor
      · exact hu_nonneg
      · intro n
        calc
          ‖β n - αStar‖ = |β n - αStar| := by rw [Real.norm_eq_abs]
          _ ≤ K * |β n - αStar| := by
                nlinarith [abs_nonneg (β n - αStar), hK_ge_one]
          _ = u n := by simp [u]
    have hRateLe :
        R[quadraticInterpolationRRateOrder] β αStar ≤
          R[quadraticInterpolationRRateOrder] u 0 := by
      exact rRate_le_of_isNonnegErrorMajorant hMajorant hu_tendsto
    exact lt_of_le_of_lt hRateLe hu_rate
  -- Remove the finite prefix to recover the source-facing rate bound for the original run.
  exact rRate_lt_one_of_tailShift hα_tendsto hβ_rate

/-- Helper for Chapter02 Theorem 2.4.3: the scalar Padovan/plastic closure consumes the tail
pairwise recurrence and returns exactly the `R`-rate field needed by the local convergence
neighborhood owner. -/
lemma quadraticInterpolationRateConsequences_ofTailPairwiseRecurrence
    {φ : ℝ → ℝ} {α : ℕ → ℝ} {αStar : ℝ}
    (hvalid : IsValidQuadraticInterpolationRun φ αStar α)
    (hstep :
      ∀ k : ℕ,
        α (k + 3) =
          quadraticInterpolationStep φ (α k) (α (k + 1)) (α (k + 2)))
    (hα_tendsto : Tendsto α atTop (nhds αStar))
    (hTailRec :
      HasQuadraticInterpolationTailPairwiseRecurrence α αStar) :
    R[quadraticInterpolationRRateOrder] α αStar < 1 := by
  let _ := hvalid
  let _ := hstep
  -- Route correction: the final asymptotic closure now works directly from the actual-error tail
  -- recurrence, so the old q-ratio/non-hit split is no longer the right owner boundary.
  exact quadraticInterpolationRRate_lt_one_ofTailPairwiseRecurrence hα_tendsto hTailRec

/-- A radius `δ` is a local quadratic-interpolation convergence neighborhood around `αStar` if
every valid sequence generated from formula `(2.4.25)` whose initial triple lies in that radius
converges to `αStar` and has convergence rate of order `quadraticInterpolationOrder`, recorded
through the canonical Chapter 1 `R`-rate bound
`R[quadraticInterpolationRRateOrder] α αStar < 1`. This keeps the neighborhood-uniform local
result in an unlabeled helper owner, so the labeled theorem below can expose the source-facing
statement directly without carrying the optional q-ratio companion in its critical path. -/
structure QuadraticInterpolationConvergenceNeighborhood
    (φ : ℝ → ℝ) (αStar δ : ℝ) : Prop where
  δ_pos : 0 < δ
  rRateConvergence :
    ∀ a₀ a₁ a₂ : ℝ,
      let α := quadraticInterpolationSequence φ a₀ a₁ a₂
      |a₀ - αStar| < δ →
      |a₁ - αStar| < δ →
      |a₂ - αStar| < δ →
      IsValidQuadraticInterpolationRun φ αStar α →
      Tendsto α atTop (nhds αStar) ∧
        R[quadraticInterpolationRRateOrder] α αStar < 1

/-- Helper for Chapter02 Theorem 2.4.3: one local derivative-control basin with positive
second-derivative lower bound already contains the full local quadratic-interpolation convergence
package. -/
lemma quadraticInterpolationConvergenceNeighborhood_ofLocalDerivativeBounds
    {φ : ℝ → ℝ} {αStar δ m M3 M4 : ℝ}
    (hδ_pos : 0 < δ)
    (hm_pos : 0 < m)
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (hLocalBounds :
      ∀ y ∈ Set.Icc (αStar - δ) (αStar + δ),
        m ≤ |iteratedDeriv 2 φ y| ∧
          |iteratedDeriv 3 φ y| ≤ M3 ∧
          |iteratedDeriv 4 φ y| ≤ M4) :
    ∃ δ0 : ℝ,
      0 < δ0 ∧ δ0 ≤ δ ∧
        QuadraticInterpolationConvergenceNeighborhood φ αStar δ0 := by
  -- Route correction: the derivative-control basin need not itself be small enough for the scalar
  -- recurrence. We first shrink to a radius `δ0 ≤ δ`, and only then try to close the recurrence
  -- and asymptotic rate fields on that smaller neighborhood.
  let K : ℝ := (8 * max M3 1) / m
  let δ0 : ℝ := min δ (1 / (2 * K))
  have hK_pos : 0 < K := by
    -- The recurrence constant is positive because `m > 0` and `max M3 1 ≥ 1`.
    dsimp [K]
    positivity
  have hδ0_pos : 0 < δ0 := by
    -- The shrunken radius stays positive because both candidate radii are positive.
    dsimp [δ0]
    refine lt_min hδ_pos ?_
    positivity
  have hδ0_le : δ0 ≤ δ := by
    -- The `min` definition records that the new radius lies inside the original basin.
    exact min_le_left _ _
  have hRunFields :
      ∀ a₀ a₁ a₂ : ℝ,
        let α := quadraticInterpolationSequence φ a₀ a₁ a₂
        |a₀ - αStar| < δ0 →
        |a₁ - αStar| < δ0 →
        |a₂ - αStar| < δ0 →
        IsValidQuadraticInterpolationRun φ αStar α →
        Tendsto α atTop (nhds αStar) ∧
          R[quadraticInterpolationRRateOrder] α αStar < 1 := by
    intro a₀ a₁ a₂
    dsimp
    intro ha₀ ha₁ ha₂ hvalid
    let α := quadraticInterpolationSequence φ a₀ a₁ a₂
    have hstep :
        ∀ k : ℕ,
          α (k + 3) =
            quadraticInterpolationStep φ (α k) (α (k + 1)) (α (k + 2)) := by
      -- Record the exact generated-step identity once so the tail recurrence and rate closure
      -- consume the same actual-run data.
      intro k
      simpa [α] using quadraticInterpolationSequence_step_eq φ a₀ a₁ a₂ k
    have hK_nonneg : 0 ≤ K := by
      -- The shrunken-radius recurrence constant is nonnegative by construction.
      dsimp [K]
      positivity
    have hKδ0 : K * δ0 < 1 := by
      -- The choice `δ0 ≤ 1 / (2 * K)` gives the strict contraction factor needed for the block
      -- majorant.
      have hδ0_le_half : δ0 ≤ 1 / (2 * K) := by
        dsimp [δ0]
        exact min_le_right _ _
      calc
        K * δ0 ≤ K * (1 / (2 * K)) := by
          exact mul_le_mul_of_nonneg_left hδ0_le_half hK_nonneg
        _ = (1 / 2 : ℝ) := by
              field_simp [hK_pos.ne']
        _ < 1 := by norm_num
    have hα_tendsto : Tendsto α atTop (nhds αStar) := by
      -- The proved maxSq step bridge already closes the topological convergence part of the local
      -- basin package.
      apply quadraticInterpolationTailTendsto_ofMaxSqStepBound
      · exact hδ0_pos
      · exact hK_nonneg
      · exact hKδ0
      · simpa [α] using
          (max_lt_iff.mpr ⟨ha₀, max_lt_iff.mpr ⟨ha₁, ha₂⟩⟩)
      · intro k
        dsimp
        intro hk
        have hwindow :
            α k ≠ α (k + 1) ∧
              α k ≠ α (k + 2) ∧
              α (k + 1) ≠ α (k + 2) ∧
              quadraticInterpolationStepDenominator φ (α k) (α (k + 1)) (α (k + 2)) ≠ 0 :=
          hvalid.windowData
        rcases hwindow with ⟨h12, h13, h23, _hden⟩
        have hk0 : |α k - αStar| < δ := by
          have hk0_le :
              |α k - αStar| ≤
                max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|) := by
            exact le_max_left _ _
          exact lt_of_lt_of_le (lt_of_le_of_lt hk0_le hk) hδ0_le
        have hk1 : |α (k + 1) - αStar| < δ := by
          have hk1_le :
              |α (k + 1) - αStar| ≤
                max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|) := by
            exact le_trans (le_max_left _ _) (le_max_right _ _)
          exact lt_of_lt_of_le (lt_of_le_of_lt hk1_le hk) hδ0_le
        have hk2 : |α (k + 2) - αStar| < δ := by
          have hk2_le :
              |α (k + 2) - αStar| ≤
                max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|) := by
            exact le_trans (le_max_right _ _) (le_max_right _ _)
          exact lt_of_lt_of_le (lt_of_le_of_lt hk2_le hk) hδ0_le
        have hstep_local :
            |αStar -
                quadraticInterpolationStep φ (α k) (α (k + 1)) (α (k + 2))| ≤
              ((8 * M3) / m) *
                (max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)) ^
                  (2 : ℕ) := by
          simpa [α] using
            StepDenominator.quadraticInterpolationStepAbsError_le_maxSq_ofLocalThirdBound
              h12 h13 h23 h_smooth h_stationary hm_pos hLocalBounds hk0 hk1 hk2
        have hcoeff :
            ((8 * M3) / m) ≤ K := by
          dsimp [K]
          have hM3_le : M3 ≤ max M3 1 := le_max_left _ _
          have h8_nonneg : 0 ≤ (8 : ℝ) := by norm_num
          have hnum_le : 8 * M3 ≤ 8 * max M3 1 := by
            exact mul_le_mul_of_nonneg_left hM3_le h8_nonneg
          have hm_inv_nonneg : 0 ≤ 1 / m := by positivity
          calc
            (8 * M3) / m = (8 * M3) * (1 / m) := by field_simp [hm_pos.ne']
            _ ≤ (8 * max M3 1) * (1 / m) := by
                  exact mul_le_mul_of_nonneg_right hnum_le hm_inv_nonneg
            _ = (8 * max M3 1) / m := by field_simp [hm_pos.ne']
        calc
          |α (k + 3) - αStar|
              = |αStar - quadraticInterpolationStep φ (α k) (α (k + 1)) (α (k + 2))| := by
                  rw [hstep k, abs_sub_comm]
          _ ≤ ((8 * M3) / m) *
                (max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)) ^
                  (2 : ℕ) := hstep_local
          _ ≤ K *
                (max |α k - αStar| (max |α (k + 1) - αStar| |α (k + 2) - αStar|)) ^
                  (2 : ℕ) := by
                    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    have hTailRec :
        HasQuadraticInterpolationTailPairwiseRecurrence α αStar := by
      -- The analytic basin entry is complete; the remaining source-facing ingredient is the
      -- actual-error tail recurrence on this valid local run.
      exact
        quadraticInterpolationTailPairwiseRecurrence
          h_smooth h_stationary hδ_pos hm_pos hLocalBounds hvalid hstep
          hα_tendsto
    have hRate :
        R[quadraticInterpolationRRateOrder] α αStar < 1 :=
      quadraticInterpolationRateConsequences_ofTailPairwiseRecurrence
        hvalid hstep hα_tendsto hTailRec
    exact ⟨hα_tendsto, hRate⟩
  refine ⟨δ0, hδ0_pos, hδ0_le, ?_⟩
  refine
    { δ_pos := hδ0_pos
      rRateConvergence := ?_ }
  · intro a₀ a₁ a₂
    dsimp
    intro ha₀ ha₁ ha₂ hvalid
    have hRun := hRunFields a₀ a₁ a₂ ha₀ ha₁ ha₂ hvalid
    exact hRun

/-- Helper for Chapter02 Theorem 2.4.3: the source smoothness and nondegeneracy hypotheses
produce a positive local neighborhood on which every valid quadratic-interpolation run generated
from `(2.4.25)` has convergence rate of order `quadraticInterpolationOrder`, recorded through the
canonical Chapter 1 `R`-rate bound `R[quadraticInterpolationRRateOrder] α αStar < 1`. -/
lemma exists_quadraticInterpolationConvergenceNeighborhood
    (φ : ℝ → ℝ) (αStar : ℝ)
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0) :
    ∃ δ : ℝ, QuadraticInterpolationConvergenceNeighborhood φ αStar δ := by
  rcases quadraticInterpolationLocalDerivativeBounds h_smooth h_nondegenerate with
    ⟨δ, hδ_pos, m, hm_pos, M3, hM3_pos, M4, hM4_pos, hLocalBounds⟩
  rcases
    quadraticInterpolationConvergenceNeighborhood_ofLocalDerivativeBounds
      hδ_pos hm_pos h_smooth h_stationary hLocalBounds with
    ⟨δ0, hδ0_pos, hδ0_le, hNeighborhood⟩
  refine ⟨δ0, hNeighborhood⟩

/-- Chapter02 Theorem 2.4.3: if `φ : ℝ → ℝ` has
continuous fourth-order derivatives and `αStar` is a nondegenerate stationary point of `φ`,
then there exists a radius `δ > 0` such that every valid quadratic-interpolation sequence
`α := quadraticInterpolationSequence φ a₀ a₁ a₂` from formula `(2.4.25)` whose initial
triple `(a₀, a₁, a₂)` lies in that neighborhood has convergence rate of order
`quadraticInterpolationOrder` (approximately `1.32`) in the canonical Chapter 1
`R`-rate sense `R[quadraticInterpolationRRateOrder] α αStar < 1`. -/
theorem quadraticInterpolation_hasConvergenceRateOfOrder
    (φ : ℝ → ℝ) (αStar : ℝ)
    (h_smooth : ContDiff ℝ 4 φ)
    (h_stationary : deriv φ αStar = 0)
    (h_nondegenerate : iteratedDeriv 2 φ αStar ≠ 0) :
    ∃ δ > 0, ∀ a₀ a₁ a₂ : ℝ,
      let α := quadraticInterpolationSequence φ a₀ a₁ a₂
      |a₀ - αStar| < δ →
      |a₁ - αStar| < δ →
      |a₂ - αStar| < δ →
      IsValidQuadraticInterpolationRun φ αStar α →
      Tendsto α atTop (nhds αStar) ∧
        R[quadraticInterpolationRRateOrder] α αStar < 1 := by
  rcases
    exists_quadraticInterpolationConvergenceNeighborhood
      φ αStar h_smooth h_stationary h_nondegenerate with
    ⟨δ, hNeighborhood⟩
  refine ⟨δ, hNeighborhood.δ_pos, ?_⟩
  intro a₀ a₁ a₂
  dsimp
  -- Project the `R`-rate field from the already-constructed local convergence neighborhood.
  exact hNeighborhood.rRateConvergence a₀ a₁ a₂
