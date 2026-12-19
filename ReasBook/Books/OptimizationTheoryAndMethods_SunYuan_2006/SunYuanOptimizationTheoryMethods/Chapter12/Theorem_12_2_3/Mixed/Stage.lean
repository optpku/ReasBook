/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_1
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1

/-! # Mixed constraints in the Wilson–Han–Powell subproblem

We use the signs in (12.2.2)–(12.2.7). With this convention the
constraint term in (12.2.11) is **minus** the pairing with the multiplier.
-/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

def A (p : StandardPenaltyProblem n m) : X → Matrix (Fin n) (Fin m) ℝ :=
  constraintGradientMatrix (fun i => gradient (p.constraint i))

def model (p : StandardPenaltyProblem n m) (x d : X) : Y :=
  linearizedConstraintValue (p.constraintMap x) (A p x) d

/-- One KKT pair of (12.2.1)–(12.2.3). The multiplier is for the
subproblem, independently of the Lagrangian approximation update. -/
structure Stage (p : StandardPenaltyProblem n m) (x d : X) (B : H) (u : Y) : Prop where
  feasible : model p x d ∈ p.feasibleConstraintSet
  station : gradient p.objective x + B.toEuclideanLin d = (A p x).toEuclideanLin u
  dual : ∀ i : Fin m, p.eqCount ≤ i.val → 0 ≤ u i
  slack : ∀ i : Fin m, p.eqCount ≤ i.val → u i * model p x d i = 0

variable {p : StandardPenaltyProblem n m}
    {x d : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {σ : ℝ}

theorem Stage.orthogonal (h : Stage p x d B u) : dotProduct (model p x d) u = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i.val p.eqCount with he | hi
  · exact mul_eq_zero_of_left ((p.mem_feasibleConstraintSet_iff _).mp h.feasible |>.1 i he) _
  · rw [mul_comm]
    exact h.slack i hi

theorem Stage.sign (h : Stage p x d B u) :
    ⟪gradient p.objective x,d⟫ = -⟪B.toEuclideanLin d,d⟫ - dotProduct u (p.constraintMap x) := by
  have hm : ⟪(A p x).toEuclideanLin u, d⟫ =
      dotProduct ((A p x).transpose.toEuclideanLin d) u := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply,
      mulVec_transpose, dotProduct_mulVec]
  have ho := h.orthogonal
  change dotProduct ((p.constraintMap x).ofLp + ((A p x).transpose.toEuclideanLin d).ofLp) u = 0 at ho
  rw [add_dotProduct, dotProduct_comm (p.constraintMap x).ofLp] at ho
  rw [← h.station, inner_add_left] at hm
  linarith only [hm, ho]

theorem Stage.descent (h : Stage p x d B u) (hu : ‖u.ofLp‖∞ ≤ σ) :
    ⟪gradient p.objective x,d⟫ - σ * (c⁽-⁾[p] x).l1Norm ≤ -⟪B.toEuclideanLin d,d⟫ := by
  have hl := multiplierDotConstraint_le_mul_constraintViolationL1 p x (-u) (by
    intro i hi
    simpa using h.dual i hi)
  have hn : 0 ≤ (c⁽-⁾[p] x).l1Norm := by
    rw [EuclideanSpace.l1Norm_eq_sum_abs]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  change dotProduct (-u.ofLp) (p.constraintMap x) ≤ ‖-u.ofLp‖∞ * _ at hl
  rw [neg_dotProduct] at hl
  have hneg : ‖-u.ofLp‖∞ = ‖u.ofLp‖∞ := by simp [linftyNorm, lpNorm]
  rw [hneg] at hl
  linarith only [h.sign, hl, mul_le_mul_of_nonneg_right hu hn]

theorem lagrangian_grad (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) (x : X) (u : Y) :
    HasGradientAt (fun y => p.lagrangian y u)
      (gradient p.objective x - (A p x).toEuclideanLin u) x := by
  simp_rw [StandardPenaltyProblem.lagrangian_eq]
  have he : (A p x).toEuclideanLin u = ∑ i, u i • gradient (p.constraint i) x := by
    ext j
    simp [toEuclideanLin, toLpLin_apply, A, constraintGradientMatrix, mulVec, dotProduct,
      mul_comm]
  rw [he]
  refine (hf.differentiable one_ne_zero x).hasGradientAt.sub (HasGradientAt.sum ?_)
  intro i _
  simpa using ((hc i).differentiable one_ne_zero x).hasGradientAt.const_mul (u i)

end MixedWilsonHanPowell
