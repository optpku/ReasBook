/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Limit
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Mixed.Quadratic
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1.Sign

/-! # The multiplier sign in Sun–Yuan (12.2.9) and (12.2.11) -/

open Filter Matrix
open scoped Topology RealInnerProductSpace

noncomputable section

namespace MixedWilsonHanPowell

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin m)
local notation "H" => Matrix (Fin n) (Fin n) ℝ

variable {p : StandardPenaltyProblem n m}
    {x d : EuclideanSpace ℝ (Fin n)} {B : Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin m)} {σ : ℝ}

/-- With nonnegative inequality multipliers as in (12.2.6) the constraint
pairing is subtracted, for either the original or symmetrized matrix. -/
theorem Pair.penalty_bound (h : Pair p x d B u) (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) (hσ : 0 ≤ σ) :
    oneSidedDirectionalDeriv (p.l1ExactPenalty σ) x d ≤
      -⟪B.toEuclideanLin d,d⟫ - σ * (c⁽-⁾[p] x).l1Norm - dotProduct u (p.constraintMap x) := by
  have hw := pair_iff.mp h
  obtain ⟨s,hs,hle⟩ := slope_bound hf hc hσ x d hw.feasible
  have hh : HasOneSidedDirectionalDerivAt (p.l1ExactPenalty σ) s x d := hs
  rw [hh.oneSidedDirectionalDeriv_eq]
  rw [hw.sign, Matrix.inner_symmetricPart_self] at hle
  unfold cost at hle
  linarith only [hle]

theorem Pair.descent (h : Pair p x d B u) (hf : ContDiff ℝ 1 p.objective)
    (hc : ∀ i, ContDiff ℝ 1 (p.constraint i)) (hσ : 0 ≤ σ) (hu : ‖u.ofLp‖∞ ≤ σ)
    (hpos : 0 < ⟪B.toEuclideanLin d,d⟫) :
    oneSidedDirectionalDeriv (p.l1ExactPenalty σ) x d < 0 := by
  have hw := pair_iff.mp h
  obtain ⟨s,hs,hle⟩ := slope_bound hf hc hσ x d hw.feasible
  have hh : HasOneSidedDirectionalDerivAt (p.l1ExactPenalty σ) s x d := hs
  rw [hh.oneSidedDirectionalDeriv_eq]
  rw [← B.inner_symmetricPart_self] at hpos
  exact lt_of_le_of_lt (hle.trans (hw.descent hu)) (neg_neg_of_pos hpos)

end MixedWilsonHanPowell

namespace PenaltySlopeExample

open MixedWilsonHanPowell StandardPenaltyProblem

def unit : X := !₂[1]

theorem column : A problem 0 = 1 := by
  have grad (i : Fin 1) : gradient (problem.constraint i) 0 = unit := by
    have hc : DifferentiableAt ℝ (problem.constraint i) 0 := by
      change DifferentiableAt ℝ (fun z : X => z 0 - 1) 0
      fun_prop
    apply ext_inner_right ℝ
    intro v
    apply (hc.hasDerivAt_line_inner_gradient _ _ v).unique
    simpa [problem, unit, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, smul_eq_mul,
      StandardPenaltyProblem.constraint] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).sub_const 1)
  ext i j
  fin_cases i
  fin_cases j
  change gradient (problem.constraint 0) 0 0 = _
  rw [grad]
  simp [unit]

/-- Minimize d²/2 subject to d ≥ 1. The inequality multiplier at d = 1
is 1 in the convention of the printed KKT system. -/
theorem unit_pair : Pair problem 0 unit 1 unit := by
  rw [pair_iff_of_symm isSymm_one]
  have hm : model problem 0 unit = 0 := by
    unfold model linearizedConstraintValue
    rw [column]
    ext i
    simp [problem, constraintMap, StandardPenaltyProblem.constraint, unit, toEuclideanLin]
  constructor
  · rw [hm,problem.mem_feasibleConstraintSet_iff]
    simp
  · rw [column]
    have hg : gradient problem.objective 0 = 0 := by
      change gradient (fun _ : X => (0:ℝ)) 0 = 0
      simp [gradient]
    rw [hg,zero_add]
  · intro i _
    fin_cases i
    norm_num [unit]
  · rw [hm]
    simp

theorem unit_deriv (σ : ℝ) :
    oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) 0 unit = -σ := by
  apply HasOneSidedDirectionalDerivAt.oneSidedDirectionalDeriv_eq
  have h : HasDerivAt (fun t : ℝ => σ * (1 - t)) (-σ) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_sub 1).const_mul σ)
  have he : (fun t : ℝ => problem.l1ExactPenalty σ (0 + t • unit)) =ᶠ[𝓝 0]
      (fun t => σ * (1 - t)) := by
    filter_upwards [gt_mem_nhds zero_lt_one] with t ht
    rw [l1ExactPenalty_apply, ← EuclideanSpace.l1Norm_eq, violation]
    have hn : t - 1 ≤ 0 := sub_nonpos.mpr ht.le
    simp [problem, unit, smul_eq_mul, min_eq_left hn, abs_of_nonpos hn]
  exact (h.congr_of_eventuallyEq he).hasDerivWithinAt

/-- The plus sign fails even at weight 1, with a positive definite
quadratic objective and an exact subproblem solution. -/
theorem printed_sign_fails :
    Pair problem 0 unit 1 unit ∧
    (QP problem 0 1).IsSearchDirection unit.ofLp ∧
    ‖unit.ofLp‖∞ ≤ 1 ∧
    -⟪(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin unit,unit⟫ -
      1 * (c⁽-⁾[problem] 0).l1Norm + dotProduct unit (problem.constraintMap 0) <
      oneSidedDirectionalDeriv (problem.l1ExactPenalty 1) 0 unit := by
  refine ⟨unit_pair, ?_, ?_, ?_⟩
  · apply ((pair_iff_of_symm isSymm_one).mp unit_pair).solves isSymm_one (μ := 1) zero_le_one
    intro v
    simp
  · simp [unit, linftyNorm, lpNorm]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    simp
  · rw [unit_deriv, violation]
    norm_num [unit, problem, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, constraintMap,
      StandardPenaltyProblem.constraint, toEuclideanLin]
    exact (neg_nonpos.mpr (sq_nonneg _)).trans_lt zero_lt_one

end PenaltySlopeExample
