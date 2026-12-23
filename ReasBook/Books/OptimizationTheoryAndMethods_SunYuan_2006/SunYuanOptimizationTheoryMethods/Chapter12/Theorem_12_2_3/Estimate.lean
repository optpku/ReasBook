/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Limit
import ReasLib.Optimization.LineSearch.ApproximateMinimum
import ReasLib.Analysis.InnerProductSpace.QuadraticActionBounds

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace WilsonHanPowellMethod

variable {n m : ℕ} {p : EqualityConstrainedProblem n m} {A : WilsonHanPowellMethod n m}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)

private lemma inner_form (B : Matrix (Fin n) (Fin n) ℝ) (v : X) :
    ⟪B.toEuclideanLin v, v⟫ = dotProduct v (WithLp.toLp 2 (B.mulVec v.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- The linearized equalities and the multiplier bound control the linear
term in the penalty directional derivative. -/
private lemma multiplier_bound (x d : X) (lam : Y) (σ : ℝ)
    (hlam : ‖lam‖∞ ≤ σ)
    (hfeas : p.constraintVector x + (p.constraintGradientMatrix x).transpose.toEuclideanLin d = 0) :
    ⟪(p.constraintGradientMatrix x).toEuclideanLin lam, d⟫ ≤ σ * ∑ i, |p.constraint i x| := by
  have ha : (p.constraintGradientMatrix x).transpose.toEuclideanLin d = -p.constraintVector x :=
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hfeas)
  have hpair : ⟪(p.constraintGradientMatrix x).toEuclideanLin lam, d⟫ =
      dotProduct ((p.constraintGradientMatrix x).transpose.toEuclideanLin d) lam := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [hpair, ha, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : |lam i| ≤ ‖lam‖∞ := by
    simpa [EuclideanSpace.linftyNorm_eq, linftyNorm, lpNorm] using norm_le_pi_norm lam.ofLp i
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  simpa using mul_le_mul_of_nonneg_right (hb.trans hlam) (abs_nonneg (p.constraint i x))

def stationarityDefect (p : EqualityConstrainedProblem n m) (x : X) (lam : Y) : X :=
  (p.constraintGradientMatrix x).toEuclideanLin lam - gradient p.objective x

/-- Quantitative bounds at the live stages. The upper quadratic bound uses
symmetry only to bound the action of B, not in the descent estimate. -/
lemma descent_and_bounds (h : A.IsFor p) (hB : A.HasUniformHessianBounds)
    (lam : ℕ → Y) (hlam : A.IsBoundedSearchMultiplierSequence lam)
    (hlive : ∀ j : ℕ, 1 ≤ j → ¬ A.terminatedAt j) :
    ∃ μ M : ℝ, 0 < μ ∧ 0 < M ∧ ∀ k : ℕ, 1 ≤ k →
      let x := A.iterate k
      let v := A.direction k
      let r := stationarityDefect p x (lam k)
      p.constraintVector x + (p.constraintGradientMatrix x).transpose.toEuclideanLin v = 0 ∧
      μ * ‖v‖ ≤ ‖r‖ ∧ ‖r‖ ≤ M * ‖v‖ ∧
      ⟪gradient p.objective x, v⟫ - A.sigma * ∑ i, |p.constraint i x| ≤ -(μ * ‖v‖^2) := by
  obtain ⟨μ,M,hm,hM,hs,hl,hu⟩ := hB
  refine ⟨μ,M,hm,hM, fun k hk => ?_⟩
  let B := A.hessianApproximation k
  let x := A.iterate k
  let v := A.direction k
  have hb : B.toEuclideanLin.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp (by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, B] using hs k hk (hlive k hk))
  have hl' (u : X) : μ * ‖u‖^2 ≤ ⟪B.toEuclideanLin u,u⟫ := by
    rw [inner_form]
    exact hl k hk (hlive k hk) u
  have hu' (u : X) : ⟪B.toEuclideanLin u,u⟫ ≤ M * ‖u‖^2 := by
    rw [inner_form]
    exact hu k hk (hlive k hk) u
  have hfeas := searchMultiplierLinearizedFeasibility A lam hlam hk (hlive k hk)
  have hstat := searchMultiplierStationarityEq A lam hlam hk (hlive k hk)
  rw [constraintValueAt_eq_problemConstraintVector p A h,
      constraintJacobianAt_eq_problemConstraintGradientMatrix p A h _ hk] at hfeas
  rw [gradientAt_eq_problemGradient p A h _ hk,
      constraintJacobianAt_eq_problemConstraintGradientMatrix p A h _ hk] at hstat
  have heq : stationarityDefect p x (lam k) = B.toEuclideanLin v := by
    unfold stationarityDefect
    rw [← hstat, add_sub_cancel_left]
  obtain ⟨hlo,hup⟩ := hb.norm_bounds_of_quadratic hm.le hM hl' hu' v
  refine ⟨hfeas, heq.symm ▸ hlo, heq.symm ▸ hup, ?_⟩
  have hmul := multiplier_bound (p := p) x v (lam k) A.sigma (hlam k hk (hlive k hk)).1 hfeas
  rw [← hstat, inner_add_left] at hmul
  change ⟪gradient p.objective x, v⟫ - A.sigma * ∑ i, |p.constraint i x| ≤ -(μ * ‖v‖^2)
  change ⟪gradient p.objective x, v⟫ + ⟪B.toEuclideanLin v, v⟫ ≤ A.sigma * ∑ i, |p.constraint i x| at hmul
  linarith [hl' v]

end WilsonHanPowellMethod
