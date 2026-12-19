/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.Subgradient.BarrierIterations
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Algorithm_7_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_65
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_66
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_16

/-! # Relative-scale complexity of the barrier subgradient algorithm

The mean in (7.3.33) changes the penalty coefficient to β(k+1)/(k+1).
On multiplying the objective by k+1 we get the next dual iterate for
the logarithmic objective, up to a constant. This identifies the given
iterates with a run of (7.3.14), using only the prescribed maximizers.
-/

noncomputable section

open Asymptotics
open Filter
open scoped BigOperators Gradient HessianDualLocalNorm

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace BarrierSubgradientMethod

section ApproximationSchedule

variable {P0 : Set E} {F ψ : E → ℝ} {ν : NNRealˣ} {x0 : P0}
variable (method : BarrierSubgradientMethod P0 F ψ ν x0)

/-- Helper for Proposition 7.34: the geometric mean of the first `k + 1` objective values along
the barrier-subgradient iterate sequence. -/
def iterateGeometricMean (k : ℕ) : ℝ :=
  positiveIterateGeometricMean
    (fun x : P0 ↦ ⟨ψ x, method.ψ_pos x.2⟩)
    method.iterate
    k

/-- Helper for Proposition 7.34: every iterate geometric mean is bounded above by the optimal
value `ψ xStar`. -/
lemma iterateGeometricMean_le_optimal
    (xStar : P0) (hoptimal : IsMaxOn ψ P0 xStar) (k : ℕ) :
    method.iterateGeometricMean k ≤ ψ xStar := by
  let ψpos : P0 → {r : ℝ // 0 < r} := fun x ↦ ⟨ψ x, method.ψ_pos x.2⟩
  have hsum :
      Finset.sum (Finset.range (k + 1)) (fun i ↦ Real.log (ψpos (method.iterate i) : ℝ)) ≤
        ((k : ℝ) + 1) * Real.log (ψ xStar) := by
    -- Optimality bounds each sampled logarithm by the optimal logarithm.
    calc
      Finset.sum (Finset.range (k + 1)) (fun i ↦ Real.log (ψpos (method.iterate i) : ℝ)) ≤
          Finset.sum (Finset.range (k + 1)) (fun _i ↦ Real.log (ψ xStar)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hiter_le : ψ (method.iterate i : E) ≤ ψ xStar :=
          (isMaxOn_iff.mp hoptimal) (method.iterate i) (method.iterate_mem i)
        exact Real.log_le_log (method.ψ_pos (method.iterate_mem i)) hiter_le
      _ = ((k : ℝ) + 1) * Real.log (ψ xStar) := by
        simp
  have hk_pos : 0 < ((k : ℝ) + 1) := by
    positivity
  have havg :
      (Finset.sum (Finset.range (k + 1)) (fun i ↦ Real.log (ψpos (method.iterate i) : ℝ))) /
          ((k : ℝ) + 1) ≤
        Real.log (ψ xStar) := by
    -- Divide the constant upper bound by the positive averaging denominator.
    refine (div_le_iff₀ hk_pos).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsum
  have hxStar_pos : 0 < ψ xStar := method.ψ_pos xStar.2
  -- Re-express the geometric mean as an exponential of averaged logarithms.
  calc
    method.iterateGeometricMean k =
        Real.exp
          ((Finset.sum (Finset.range (k + 1)) (fun i ↦ Real.log (ψpos (method.iterate i) : ℝ))) /
            ((k : ℝ) + 1)) := by
      rw [iterateGeometricMean, positiveIterateGeometricMean_eq_exp_average_log]
    _ ≤ Real.exp (Real.log (ψ xStar)) := Real.exp_le_exp_of_le havg
    _ = ψ xStar := by
      rw [Real.exp_log hxStar_pos]

include method in
/-- Helper for Proposition 7.34: the scaled logarithmic subgradient has Hessian-dual local norm at
most `1` at every feasible point. -/
lemma barrierDirectionDualNorm_le_one
    [HasPositiveDefiniteHessianOn P0 F]
    (hψ_dual_bound :
      ∀ x : P0,
        HessianDualLocalNorm.ofPosDefMem F x.2
            (InnerProductSpace.toDualMap ℝ E (∇ ψ x)) ≤
          ψ x) :
    ∀ x : P0,
      HessianDualLocalNorm.ofPosDefMem F x.2
          (InnerProductSpace.toDualMap ℝ E (barrierSubgradientDirection ψ x)) ≤
        (1 : ℝ) := by
  intro x
  have hψ_pos : 0 < ψ x := method.ψ_pos x.2
  have hψ_inv_nonneg : 0 ≤ (ψ x)⁻¹ := inv_nonneg.mpr hψ_pos.le
  have hdual_eq :
      InnerProductSpace.toDualMap ℝ E (barrierSubgradientDirection ψ x) =
        (ψ x)⁻¹ • InnerProductSpace.toDualMap ℝ E (∇ ψ x) := by
    -- Push the primal scaling through the Riesz map before applying dual-norm homogeneity.
    rw [barrierSubgradientDirection_def]
    simpa using (InnerProductSpace.toDualMap ℝ E).map_smul ((ψ x)⁻¹) (∇ ψ x)
  let hPos : (hessian F (x : E)).IsPositive :=
    HasPositiveDefiniteHessianOn.hessian_isPositive_of_mem x.2
  let hInv : (hessian F (x : E)).IsInvertible :=
    hessian_isInvertible_of_det_ne_zero
      (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem x.2)
  calc
    HessianDualLocalNorm.ofPosDefMem F x.2
        (InnerProductSpace.toDualMap ℝ E (barrierSubgradientDirection ψ x)) =
        HessianDualLocalNorm.ofPosDefMem F x.2
          ((ψ x)⁻¹ • InnerProductSpace.toDualMap ℝ E (∇ ψ x)) := by
            rw [hdual_eq]
    _ = (ψ x)⁻¹ *
          HessianDualLocalNorm.ofPosDefMem F x.2
            (InnerProductSpace.toDualMap ℝ E (∇ ψ x)) := by
          -- Nonnegative scalar homogeneity of the Hessian-dual norm handles the `1 / ψ(x)` factor.
          simpa [HessianDualLocalNorm.ofPosDefMem, smul_eq_mul] using
            dualLocalNorm_smul_nonneg F (x : E) hPos hInv
              (InnerProductSpace.toDualMap ℝ E (∇ ψ x)) hψ_inv_nonneg
    _ ≤ (ψ x)⁻¹ * ψ x := by
          exact mul_le_mul_of_nonneg_left (hψ_dual_bound x) hψ_inv_nonneg
    _ = 1 := by
          rw [inv_mul_cancel₀ hψ_pos.ne']


private lemma parameter_pos (ν : NNRealˣ) : 0 < (ν : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ν.ne_zero)

private def rateBeta (ν : NNRealˣ) (i : ℕ) : {x : ℝ // 0 < x} :=
  ⟨barrierSubgradientBeta 1 ⟨(ν : ℝ), parameter_pos ν⟩ i,
    zero_lt_one.trans (BarrierSubgradientSchedule.beta_gt (M := 1) (by simp) _ _)⟩

include method in
private lemma log_support [hB : IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F]
    (hψ : ConcaveOn ℝ P0 ψ) (x y : P0) :
    Real.log (ψ y) - Real.log (ψ x) ≤
      inner ℝ (barrierSubgradientDirection ψ x) ((y : E) - x) := by
  have hx := method.ψ_pos x.2
  have hy := method.ψ_pos y.2
  have hg := (method.ψ_differentiableOn.differentiableAt
    (hB.toIsStandardSelfConcordantOn.isOpen_domain.mem_nhds x.2)).hasGradientAt
  have ht := concaveOn_le_tangent_of_hasGradientAt hψ x.2 y.2 hg
  rw [← Real.log_div hy.ne' hx.ne', barrierSubgradientDirection_def, real_inner_smul_left]
  refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans ?_
  rw [← div_eq_inv_mul, sub_le_iff_le_add, div_le_iff₀ hx, add_mul,
    div_mul_cancel₀ _ hx.ne']
  linarith

private def logDual (n : ℕ) : StrongDual ℝ E :=
  ∑ j ∈ Finset.range n, InnerProductSpace.toDualMap ℝ E
    (barrierSubgradientDirection ψ (method.iterate j : E))

private lemma logDual_active (hc : IsMinOn F P0 (x0 : E)) (i : ℕ) :
    (method.iterate i : E) ∈ Argmaxβ P0 F (rateBeta ν i) (method.logDual i) := by
  rw [argmaxBeta_iff_score]
  refine ⟨(method.iterate i).2, ?_⟩
  intro y hy
  cases i with
  | zero =>
    simp only [logDual, Finset.range_zero, Finset.sum_empty, ContinuousLinearMap.zero_apply,
      zero_sub, neg_le_neg_iff, method.iterate_zero]
    exact mul_le_mul_of_nonneg_left (hc hy) (rateBeta ν 0).2.le
  | succ k =>
    let n := (k : ℝ) + 1
    let b := (rateBeta ν (k + 1) : ℝ)
    let d := fun j => barrierSubgradientDirection ψ (method.iterate j : E)
    let C := ∑ j ∈ Finset.range (k + 1), inner ℝ (d j) (method.iterate j : E)
    have hn : 0 < n := by dsimp [n]; positivity
    have he (z : E) :
        n * barrierSubgradientStepObjective F ψ ν x0 method.iterate k z =
          method.logDual (k + 1) z - b * F z + (b * F x0 - C) := by
      have hu : barrierSubgradientPenaltyWeight ν k = b / n :=
        BarrierSubgradientSchedule.penalty_weight_eq_beta_div ν k
      rw [barrierSubgradientStepObjective_apply, hu, mul_sub, ← mul_assoc,
        mul_one_div_cancel hn.ne', one_mul, ← mul_assoc, mul_div_cancel₀ _ hn.ne']
      have eval (u w : E) : InnerProductSpace.toDualMap ℝ E u w = inner ℝ u w := rfl
      simp only [inner_sub_right, Finset.sum_sub_distrib, logDual, ContinuousLinearMap.sum_apply,
        eval, C, d]
      ring
    have hm := mul_le_mul_of_nonneg_left ((isMaxOn_iff.mp (method.step_isMax k)) y hy) hn.le
    rw [he, he] at hm
    exact le_of_add_le_add_right hm

/-- The trajectory of (7.3.33) with the accumulated logarithmic gradients. -/
private def logRun [IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F]
    (hc : IsMinOn F P0 (x0 : E)) (hψ : ConcaveOn ℝ P0 ψ) :
    BarrierSubgradientRun P0 where
  F := F
  iterate := method.iterate
  subgradient x := barrierSubgradientDirection ψ x
  stepSize _ := ⟨1, one_pos⟩
  beta := rateBeta ν
  dualIterate := method.logDual
  dualIterate_zero := by simp [logDual]
  update i := by simp [logDual, Finset.sum_range_succ]
  active := method.logDual_active hc
  antitone_pairing i := by
    have h1 := method.log_support hψ (method.iterate i) (method.iterate 0)
    have h2 := method.log_support hψ (method.iterate 0) (method.iterate i)
    rw [← neg_sub (method.iterate i : E) (method.iterate 0 : E), inner_neg_right] at h1
    linarith only [h1, h2]

/-- Theorem 7.3.3 in logarithmic form. The initial point is the analytic
center (7.3.2) and the penalty is the one printed in (7.3.33). -/
lemma log_average_gap_le_explicit_rate
    (xStar : P0) (hc : IsMinOn F P0 (x0 : E)) (hn : 1 ≤ (ν : ℝ))
    [IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F]
    [HasPositiveDefiniteHessianOn P0 F]
    (hψ_concave : ConcaveOn ℝ P0 ψ)
    (hψ_dual_bound :
      ∀ x : P0,
        HessianDualLocalNorm.ofPosDefMem F x.2
            (InnerProductSpace.toDualMap ℝ E (∇ ψ x)) ≤
          ψ x)
    (k : ℕ) :
    Real.log (ψ xStar) -
        (Finset.sum (Finset.range (k + 1)) (fun i ↦ Real.log (ψ (method.iterate i : E))) ) /
          ((k : ℝ) + 1) ≤
      barrierSubgradientRelativeAccuracyDelta (ν : ℝ) k := by
  let run := method.logRun hc hψ_concave
  haveI : IsSelfConcordantBarrierOnWith P0 (ν : NNReal) run.F :=
    (inferInstance : IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F)
  haveI : HasPositiveDefiniteHessianOn P0 run.F :=
    (inferInstance : HasPositiveDefiniteHessianOn P0 F)
  have hr := run.maximalGap_le_rate 1 (ν : NNReal) hn (parameter_pos ν)
    (fun i => method.barrierDirectionDualNorm_le_one hψ_dual_bound (method.iterate i))
    (fun _ => rfl) (fun _ => rfl) k
  have he : ((run.gapFunction k xStar : ℝ) : EReal) ≤ run.maximalGap k := by
    rw [BarrierSubgradientRun.maximalGap, barrierSubgradientMaximalGap_def]
    exact le_sSup ⟨xStar, rfl⟩
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  have hb : run.gapFunction k xStar / ((k : ℝ) + 1) ≤
      barrierSubgradientRelativeAccuracyDelta (ν : ℝ) k := by
    have ht := (EReal.div_le_div_right_of_nonneg
      (by exact_mod_cast hpos.le : 0 ≤ (((k : ℝ) + 1 : ℝ) : EReal)) he).trans hr
    rw [NNReal.coe_one, one_mul] at ht
    exact EReal.coe_le_coe_iff.mp ht
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (Real.log (ψ xStar) - Real.log (ψ (method.iterate i : E))) ≤ run.gapFunction k xStar := by
    refine Finset.sum_le_sum fun i _ => ?_
    change _ ≤ (1 : ℝ) * inner ℝ (barrierSubgradientDirection ψ (method.iterate i : E))
      ((xStar : E) - (method.iterate i : E))
    rw [one_mul]
    exact method.log_support hψ_concave (method.iterate i) xStar
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsum
  have hu := (div_le_div_of_nonneg_right hsum hpos.le).trans hb
  rwa [sub_div, mul_div_cancel_left₀ _ hpos.ne'] at hu

/-- Both sides of relative log-scale accuracy for the geometric mean. -/
lemma positiveIterateGeometricMean_isRelativeScaleDeltaApproximation
    (xStar : P0) (hoptimal : IsMaxOn ψ P0 xStar)
    [IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F]
    [HasPositiveDefiniteHessianOn P0 F]
    (hc : IsMinOn F P0 (x0 : E)) (hn : 1 ≤ (ν : ℝ))
    (hψ_concave : ConcaveOn ℝ P0 ψ)
    (hψ_dual_bound :
      ∀ x : P0,
        HessianDualLocalNorm.ofPosDefMem F x.2
            (InnerProductSpace.toDualMap ℝ E (∇ ψ x)) ≤
          ψ x)
    (k : ℕ) :
    IsRelativeScaleDeltaApproximation
      (ψ xStar)
      (barrierSubgradientRelativeAccuracyDelta (ν : ℝ) k)
      (method.iterateGeometricMean k) := by
  let ψpos : P0 → {r : ℝ // 0 < r} := fun x ↦ ⟨ψ x, method.ψ_pos x.2⟩
  let ψStar : {r : ℝ // 0 < r} := ⟨ψ xStar, method.ψ_pos xStar.2⟩
  refine ⟨
    method.ψ_pos xStar.2,
    barrierSubgradientRelativeAccuracyDelta_pos (parameter_pos ν) k,
    ?_,
    ?_⟩
  · -- Optimality gives the upper half of the relative-scale approximation.
    exact method.iterateGeometricMean_le_optimal xStar hoptimal k
  · -- Exponentiating the log-gap estimate gives the lower half.
    simpa [iterateGeometricMean, ψpos, ψStar] using
      positiveIterateGeometricMean_ge_optimal_mul_exp_neg_rate_of_log_rate
        (ψ := ψpos)
        (x := method.iterate)
        ψStar
        k
        (method.log_average_gap_le_explicit_rate
          xStar hc hn hψ_concave hψ_dual_bound k)

/-- Helper for Proposition 7.34: enlarging the tolerance parameter preserves the relative-scale
approximation property. -/
lemma relativeScaleDeltaApproximation_of_le_delta
    {phiStar δ₀ δ phiBar : ℝ}
    (h : IsRelativeScaleDeltaApproximation phiStar δ₀ phiBar)
    (hδ : δ₀ ≤ δ) :
    IsRelativeScaleDeltaApproximation phiStar δ phiBar := by
  rcases h with ⟨hphiStar_pos, hδ₀_pos, hupper, hlower⟩
  refine ⟨hphiStar_pos, lt_of_lt_of_le hδ₀_pos hδ, hupper, ?_⟩
  have hexp : Real.exp (-δ) ≤ Real.exp (-δ₀) := by
    exact Real.exp_le_exp_of_le (by linarith)
  -- Only the lower exponential threshold changes when the tolerance increases.
  calc
    phiStar * Real.exp (-δ) ≤ phiStar * Real.exp (-δ₀) := by
      exact mul_le_mul_of_nonneg_left hexp hphiStar_pos.le
    _ ≤ phiBar := hlower

/-- Proposition 7.34: for the barrier-subgradient approximation scheme `(7.3.33)` applied to a
concave maximization problem of the form `(7.3.29)`, there exists an iteration schedule `N(δ)`
such that the geometric-mean output after `N(δ)` steps is a relative-`δ` approximation of
`ψ(x⋆)`, where the method parameter is the same barrier parameter `ν` that indexes the explicit
rate, and `N(δ)` has soft complexity `\tilde O(ν / δ²)` as `δ ↓ 0`. -/
theorem exists_relativeScaleDeltaApproximation_schedule
    (xStar : P0) (hoptimal : IsMaxOn ψ P0 xStar)
    [IsSelfConcordantBarrierOnWith P0 (ν : NNReal) F]
    [HasPositiveDefiniteHessianOn P0 F]
    (hc : IsMinOn F P0 (x0 : E)) (hn : 1 ≤ (ν : ℝ))
    (hψ_concave : ConcaveOn ℝ P0 ψ)
    (hψ_dual_bound :
      ∀ x : P0,
        HessianDualLocalNorm.ofPosDefMem F x.2
            (InnerProductSpace.toDualMap ℝ E (∇ ψ x)) ≤
          ψ x) :
    ∃ N : ℝ → ℕ,
      (∀ ⦃δ : ℝ⦄, 0 < δ →
        IsRelativeScaleDeltaApproximation (ψ xStar) δ
          (method.iterateGeometricMean (N δ))) ∧
        (fun δ ↦ (N δ : ℝ)) =Õ[fun δ ↦ ⌈(ν : ℝ) / δ ^ (2 : ℕ)⌉₊;
          nhdsWithin (0 : ℝ) (Set.Ioi 0)]
          (fun δ ↦ (ν : ℝ) / δ ^ (2 : ℕ)) := by
  refine ⟨BarrierSubgradientSchedule.lastIndex (ν : ℝ), ?_,
    BarrierSubgradientSchedule.lastIndex_isSoftBigO (parameter_pos ν)⟩
  intro δ hδ
  exact relativeScaleDeltaApproximation_of_le_delta
    (method.positiveIterateGeometricMean_isRelativeScaleDeltaApproximation xStar
      hoptimal hc hn hψ_concave hψ_dual_bound _)
    (BarrierSubgradientSchedule.rate_lastIndex_le (parameter_pos ν) hδ)

end ApproximationSchedule

/-- For a genuine barrier on the closed feasible set, Lemma 7.13
supplies the norm bound on its interior and the parameter is at least one. -/
theorem schedule_of_barrier {Q : Set E} {F ψ : E → ℝ} {ν : NNRealˣ} {x0 : interior Q}
    (method : BarrierSubgradientMethod (interior Q) F ψ ν x0)
    [hB : IsSelfConcordantBarrierForWith Q (ν : NNReal) F]
    [HasPositiveDefiniteHessianOn (interior Q) F]
    (hc : IsMinOn F (interior Q) (x0 : E))
    (xStar : interior Q) (hoptimal : IsMaxOn ψ (interior Q) xStar)
    (hψ : ConcaveOn ℝ (interior Q) ψ) :
    ∃ N : ℝ → ℕ,
      (∀ ⦃δ : ℝ⦄, 0 < δ →
        IsRelativeScaleDeltaApproximation (ψ xStar) δ
          (method.iterateGeometricMean (N δ))) ∧
        (fun δ ↦ (N δ : ℝ)) =Õ[fun δ ↦ ⌈(ν : ℝ) / δ ^ (2 : ℕ)⌉₊;
          nhdsWithin (0 : ℝ) (Set.Ioi 0)]
          (fun δ ↦ (ν : ℝ) / δ ^ (2 : ℕ)) := by
  have hs := hB.toIsSelfConcordantBarrierOnWith.toIsStandardSelfConcordantOn
  letI : Fact (ClosedConvexFunction (fenchelPrimalExtension (interior Q) F)) :=
    ⟨hs.convexOn.closed_extension_of_boundary_growth hs.contDiffOn.continuousOn
      (fun x _ hx ht => hB.hasBarrierBoundaryGrowthOn x ht (frontier_interior_subset hx))⟩
  refine method.exists_relativeScaleDeltaApproximation_schedule xStar hoptimal hc
    (by exact_mod_cast hB.one_le_parameter) hψ ?_
  intro x
  have hg := (method.ψ_differentiableOn.differentiableAt
    (isOpen_interior.mem_nhds x.2)).hasGradientAt
  exact dualLocalNorm_gradient_le_value_of_concaveOn_pos
    hB.toIsSelfConcordantBarrierOnWith x.2 hg hψ method.ψ_pos
    (HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem x.2)

end BarrierSubgradientMethod

end
