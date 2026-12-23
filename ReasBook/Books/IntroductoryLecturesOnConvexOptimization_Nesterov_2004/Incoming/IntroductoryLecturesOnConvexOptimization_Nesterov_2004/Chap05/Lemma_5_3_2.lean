/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_2.Common
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_20
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Proposition_5_3_2

-- Declarations for this item will be appended below by the statement pipeline.

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper for Lemma 5.3.2: at a domain point of a `ν`-self-concordant barrier, the gradient
covector has Hessian dual local norm at most `√ν`. -/
lemma barrier_gradient_hessianDualLocalNorm_ofDetNeZero_le_sqrt
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F] {x : dom}
    (hH : (fderiv ℝ (∇ F) (x : E)).det ≠ 0) :
    HessianDualLocalNorm.ofDetNeZero F (x : E)
      (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 x.2) hH
      ((InnerProductSpace.toDual ℝ E) (∇ F (x : E))) ≤
      Real.sqrt (ν : ℝ) := by
  let hPos : (hessian F (x : E)).IsPositive :=
    IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 x.2
  let hInv : (hessian F (x : E)).IsInvertible := hessian_isInvertible_of_det_ne_zero hH
  have hpair :
      inner ℝ (∇ F (x : E)) ((hessian F (x : E)).inverse (∇ F (x : E))) ≤ (ν : ℝ) := by
    refine
      (barrier_parameter_bound_iff_gradient_inverse_hessian_gradient_le
        (F := F) (ν := ν) (x := (x : E)) hPos hInv).1 ?_
    intro u
    exact IsSelfConcordantBarrierOnWith.barrier_parameter_bound_of_mem ν x.2 u
  -- Rewrite the norm as the square root of the inverse-Hessian pairing and invoke Proposition 5.3.2.
  rw [HessianDualLocalNorm.ofDetNeZero_def]
  simpa [InnerProductSpace.toDual_apply_apply] using!
    (Real.sqrt_le_sqrt_iff ν.2).2 hpair

-- Proof sketch: rewrite the approximate-centering hypothesis as
-- `t ‖c‖*_x ≤ ‖t c + ∇ F(x)‖*_x + ‖∇ F(x)‖*_x` by the triangle inequality for the dual local norm.
-- Then use the barrier gradient estimate `‖∇ F(x)‖*_x ≤ √ν`, which is the inverse-Hessian form of
-- the barrier-parameter bound, and divide by the positive scalar `t`.
/-- Lemma 5.3.2: if `x` in the domain of a `ν`-self-concordant barrier `F` satisfies the
approximate-centering condition `‖t c + ∇ F(x)‖*ₓ ≤ β` for some `t > 0`, then the dual local norm
of the objective vector is bounded by `‖c‖*ₓ ≤ (β + √ν) / t`. -/
theorem dualLocalNorm_objectiveVector_le_add_sqrt_barrierParameter_div
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E) {t β : ℝ} (ht : 0 < t)
    {x : dom}
    (hH : (fderiv ℝ (∇ F) (x : E)).det ≠ 0)
    (happrox :
      HessianDualLocalNorm.ofDetNeZero F (x : E)
        (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 x.2) hH
        ((InnerProductSpace.toDual ℝ E) (t • c + ∇ F (x : E))) ≤ β) :
    HessianDualLocalNorm.ofDetNeZero F (x : E)
      (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 x.2) hH
      ((InnerProductSpace.toDual ℝ E) c) ≤
      (β + Real.sqrt (ν : ℝ)) / t := by
  let hPos : (hessian F (x : E)).IsPositive :=
    IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 x.2
  have hsplit :
      (InnerProductSpace.toDual ℝ E) (t • c) =
        (InnerProductSpace.toDual ℝ E) (t • c + ∇ F (x : E)) +
          (InnerProductSpace.toDual ℝ E) (-∇ F (x : E)) := by
    rw [← map_add]
    simp
  have hgrad :
      HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
        ((InnerProductSpace.toDual ℝ E) (∇ F (x : E))) ≤
        Real.sqrt (ν : ℝ) :=
    barrier_gradient_hessianDualLocalNorm_ofDetNeZero_le_sqrt (ν := ν) (F := F) hH
  have hscaled_bound :
      HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
        ((InnerProductSpace.toDual ℝ E) (t • c)) ≤
        β + Real.sqrt (ν : ℝ) := by
    -- Rewrite `t • c` as the residual plus the negated gradient and apply the triangle inequality.
    calc
      HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
          ((InnerProductSpace.toDual ℝ E) (t • c)) =
          HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            (((InnerProductSpace.toDual ℝ E) (t • c + ∇ F (x : E))) +
              ((InnerProductSpace.toDual ℝ E) (-∇ F (x : E)))) := by
        rw [hsplit]
      _ ≤ HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            ((InnerProductSpace.toDual ℝ E) (t • c + ∇ F (x : E))) +
          HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            ((InnerProductSpace.toDual ℝ E) (-∇ F (x : E))) := by
        exact hessianDualLocalNorm_ofDetNeZero_add_le hPos hH _ _
      _ = HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            ((InnerProductSpace.toDual ℝ E) (t • c + ∇ F (x : E))) +
          HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            ((InnerProductSpace.toDual ℝ E) (∇ F (x : E))) := by
        rw [map_neg, hessianDualLocalNorm_ofDetNeZero_neg hPos hH]
      _ ≤ β + Real.sqrt (ν : ℝ) := add_le_add happrox hgrad
  have hsmul :
      HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
        ((InnerProductSpace.toDual ℝ E) (t • c)) =
        t *
          HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            ((InnerProductSpace.toDual ℝ E) c) := by
    -- Positive homogeneity pulls the scalar `t` out of the fixed local dual norm.
    simpa [HessianDualLocalNorm.ofDetNeZero, smul_eq_mul] using
      dualLocalNorm_smul_nonneg F (x : E) hPos
        (hessian_isInvertible_of_det_ne_zero hH)
        ((InnerProductSpace.toDual ℝ E) c) ht.le
  have hobjective :
      t *
          HessianDualLocalNorm.ofDetNeZero F (x : E) hPos hH
            ((InnerProductSpace.toDual ℝ E) c) ≤
        β + Real.sqrt (ν : ℝ) := by
    rw [hsmul] at hscaled_bound
    exact hscaled_bound
  -- Divide the controlled quantity by the positive scalar `t`.
  exact (le_div_iff₀ ht).2 (by simpa [mul_comm] using hobjective)

end
