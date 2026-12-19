/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Core
import ReasLib.Optimization.LineSearch.ApproximateMinimum
import ReasLib.Analysis.InnerProductSpace.QuadraticActionBounds

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace WilsonHanPowellMethod

variable {n m : ℕ} {p : EqualityConstrainedProblem n m} {A : WilsonHanPowellMethod n m}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)

def lineMerit (p : EqualityConstrainedProblem n m) (σ : ℝ) (x : X) : ℝ :=
  p.objective x + σ * ∑ i, |p.constraint i x|

lemma lineMerit_continuous (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i : Fin m, ContDiff ℝ 1 (p.constraint i)) (σ : ℝ) :
    Continuous (lineMerit p σ) :=
  hf.continuous.add (continuous_const.mul
    (continuous_finsetSum _ (fun i _ => (hc i).continuous.abs)))

lemma lineMerit_step (h : A.IsFor p)
    (hlive : ∀ j : ℕ, 1 ≤ j → ¬ A.terminatedAt j)
    (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) A.delta) :
    lineMerit p A.sigma (A.iterate (k + 1 + 1)) ≤
      lineMerit p A.sigma (A.iterate (k + 1) + t • A.direction (k + 1)) +
        A.lineSearchError (k + 1) := by
  have hk : 1 ≤ k + 1 := by omega
  have hcmp := ((A.approximatePenaltyStepAt_iff (k+1)).mp
    (A.approximatePenaltyStep_at hk (hlive _ hk))).2 t ht
  rw [A.iterate_succ_eq_trialPoint hk (hlive _ hk)]
  dsimp only at hcmp
  rw [toStandardPenaltyProblem_nonsmoothExactPenalty_apply,
    toStandardPenaltyProblem_nonsmoothExactPenalty_apply] at hcmp
  simpa only [h.objectiveFunction_eq, h.constraintFunction_eq, EuclideanSpace.l1Norm_eq_sum_abs,
    EqualityConstrainedProblem.constraintVector_apply, lineMerit, wilsonHanPowellTrialPoint_eq,
    ReasLib.Optimization.WilsonHanPowell.trialPoint_eq]
    using hcmp

private lemma grad_line (f : X → ℝ) (hf : ContDiff ℝ 1 f) (x v : X) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) ⟪gradient f x, v⟫ 0 := by
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hg : HasGradientAt f (gradient f x) (x + (0 : ℝ) • v) := by
    simpa using (hf.differentiable (by norm_num) x).hasGradientAt
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hg.hasFDerivAt.comp_hasDerivAt 0 hpath

lemma lineMerit_right_deriv (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i : Fin m, ContDiff ℝ 1 (p.constraint i))
    (σ : ℝ) (x v : X)
    (hfeas : p.constraintVector x +
      (p.constraintGradientMatrix x).transpose.toEuclideanLin v = 0) :
    HasDerivWithinAt (fun t : ℝ => lineMerit p σ (x + t • v))
      (⟪gradient p.objective x, v⟫ - σ * ∑ i, |p.constraint i x|) (Set.Ici 0) 0 := by
  have hi (i : Fin m) :
      HasDerivWithinAt (fun t : ℝ => |p.constraint i (x + t • v)|)
        (-|p.constraint i x|) (Set.Ici 0) 0 := by
    have hlin : p.constraint i (x + (0 : ℝ) • v) + ⟪gradient (p.constraint i) x, v⟫ = 0 := by
      have he := congrArg (fun z : Y => z i) hfeas
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        EqualityConstrainedProblem.constraintGradientMatrix_apply] using he
    simpa using eqViolationCoordinate_hasDerivWithinAt_of_linearizedEqZero
      (grad_line _ (hc i) x v).hasDerivWithinAt hlin
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hi i
  simpa [lineMerit, Finset.sum_neg_distrib, sub_eq_add_neg] using!
    ((grad_line _ hf x v).hasDerivWithinAt.add (hsum.const_mul σ))

lemma tendstoAction {M : ℕ → Matrix (Fin n) (Fin m) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {w : ℕ → Y} {y : Y} (hM : Tendsto M atTop (𝓝 B))
    (hw : Tendsto w atTop (𝓝 y)) :
    Tendsto (fun j => (M j).toEuclideanLin (w j)) atTop (𝓝 (B.toEuclideanLin y)) := by
  have hc : Continuous (fun z : Matrix (Fin n) (Fin m) ℝ × Y =>
      z.1.toEuclideanLin z.2) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_fst.matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  have hlim := hc.continuousAt.tendsto.comp (hM.prodMk_nhds hw)
  exact hlim

end WilsonHanPowellMethod
