/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_14.Interval
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_34

/-! # The initial point in the explicit relative-scale estimate -/

noncomputable section
open Set InnerProductSpace
open scoped Gradient

namespace IntervalTilt.Start

attribute [local instance] pd
local instance cert : IsSelfConcordantBarrierOnWith P ((1:NNRealˣ):NNReal) F := barrier

private def x₀ : P := ⟨99/100, by norm_num [P]⟩
private def ψ (x : ℝ) := 1 - x
private def direction := barrierSubgradientDirection ψ

private theorem gradψ (x : ℝ) : ∇ ψ x = -1 := by
  rw [gradient_eq_deriv']
  exact ((hasDerivAt_id' x).const_sub (1:ℝ)).deriv

private theorem norm_bound (x : P) : HessianDualLocalNorm.ofPosDefMem F x.2
    (InnerProductSpace.toDualMap ℝ ℝ (∇ ψ x)) ≤ ψ x := by
  rw [HessianDualLocalNorm.ofPosDefMem_def, gradψ]
  change Real.sqrt (toDual ℝ ℝ (-1) ((hessian F x).inverse
    ((toDual ℝ ℝ).symm (toDual ℝ ℝ (-1))))) ≤ _
  rw [LinearIsometryEquiv.symm_apply_apply, toDual_apply_apply, Real.inner_apply, inverse x.2]
  have hp : 0 < 1 - (x : ℝ) := sub_pos.mpr x.2.2
  apply Real.sqrt_le_iff.mpr
  refine ⟨hp.le, ?_⟩
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, H, ψ, inv_div]
  have hl := slack.mpr x.2
  field_simp
  nlinarith only [show 0 ≤ (1 - (x:ℝ))^4 by positivity]

private def b (k : ℕ) : {r : ℝ // 0 < r} :=
  ⟨barrierSubgradientPenaltyWeight 1 k, by
    unfold barrierSubgradientPenaltyWeight
    simp only [Units.val_one, NNReal.coe_one]
    positivity⟩

private def time (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

private def state : ℕ → P × ℝ
  | 0 => (x₀, 0)
  | k+1 =>
    let r := state k
    let s := r.2 + direction r.1
    (pick (b k) (toDual ℝ ℝ (time k * s)), s)

private def seq (i : ℕ) := (state i).1

private theorem acc (k : ℕ) : (state k).2 =
    ∑ i ∈ Finset.range k, direction (seq i) := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private theorem step_max (k : ℕ) :
    IsMaxOn (barrierSubgradientStepObjective F ψ 1 x₀ seq k) P (seq (k+1) : ℝ) := by
  let u := toDual ℝ ℝ (time k * (state (k+1)).2)
  let C := (b k : ℝ) * F x₀ -
    time k * ∑ i ∈ Finset.range (k+1), direction (seq i) * (seq i : ℝ)
  have he (z : ℝ) : barrierSubgradientStepObjective F ψ 1 x₀ seq k z =
      u z - (b k : ℝ) * F z + C := by
    change time k * (∑ i ∈ Finset.range (k+1), inner ℝ (direction (seq i)) (z - (seq i : ℝ))) -
      (b k : ℝ) * (F z - F x₀) = _
    unfold u C
    rw [toDual_apply_apply, Real.inner_apply, acc]
    simp only [Real.inner_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have h : (seq (k+1) : ℝ) ∈ Argmaxβ P F (b k) u := active _ _
  apply isMaxOn_iff.mpr
  intro y hy
  rw [he, he]
  exact add_le_add_left (((argmaxBeta_iff_score P _ _).mp h).2 y hy) _

private def run : BarrierSubgradientMethod P F ψ 1 x₀ where
  ψ_differentiableOn := by unfold ψ; fun_prop
  ψ_pos := fun _ h => sub_pos.mpr h.2
  iterate := seq
  iterate_zero := rfl
  step_isMax := step_max

private theorem gap : ((99 : ℝ) : EReal) ≤ barrierSubgradientMaximalGap run.iterate
    (fun i ↦ barrierSubgradientDirection ψ (run.iterate i : ℝ)) (fun _ => 1) 0 := by
  let y : P := ⟨0, by norm_num [P]⟩
  rw [barrierSubgradientMaximalGap_def]
  apply le_sSup
  refine ⟨y, ?_⟩
  have hx : run.iterate 0 = x₀ := rfl
  norm_num [barrierSubgradientGapFunction, hx, barrierSubgradientDirection, gradψ, y,
    Real.inner_apply, ψ, x₀]

/-- The original hypotheses allow x₀ = 99/100. At k = 0 the feasible
point 0 alone gives a gap of 99. -/
theorem not_maximalGapRatio_le_explicitRate :
    ¬ ∀ {P0 : Set ℝ} {F ψ : ℝ → ℝ} {ν : NNRealˣ} {x0 : P0}
    (method : BarrierSubgradientMethod P0 F ψ ν x0)
    [IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F]
    [HasPositiveDefiniteHessianOn P0 F]
    (_hψ_dual_bound :
      ∀ x : P0,
        HessianDualLocalNorm.ofPosDefMem F x.2
            (InnerProductSpace.toDualMap ℝ ℝ (∇ ψ x)) ≤
          ψ x)
    (k : ℕ),
    barrierSubgradientMaximalGap
        method.iterate
        (fun i ↦ barrierSubgradientDirection ψ (method.iterate i : ℝ))
        (fun _ ↦ (1 : ℝ))
        k /
      ((k : ℝ) + 1) ≤
        (barrierSubgradientRelativeAccuracyDelta (ν : ℝ) k : EReal) := by
  intro h
  have hc := h run norm_bound 0
  rw [Nat.cast_zero, EReal.coe_zero, zero_add, ← EReal.coe_one] at hc
  have hp : (0 : EReal) ≤ ((1:ℝ) : EReal) := by simp
  have ha := (EReal.div_le_div_right_of_nonneg hp gap).trans hc
  rw [← EReal.coe_div, div_one] at ha
  have hh : (99:ℝ) ≤ barrierSubgradientRelativeAccuracyDelta ((1:NNRealˣ):ℝ) 0 := by
    exact_mod_cast ha
  norm_num [barrierSubgradientRelativeAccuracyDelta] at hh
  linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (7/2:ℝ))]

end IntervalTilt.Start
