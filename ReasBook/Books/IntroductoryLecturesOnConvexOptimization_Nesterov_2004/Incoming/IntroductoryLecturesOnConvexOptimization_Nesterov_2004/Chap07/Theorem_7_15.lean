/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.Subgradient.BarrierSchedule
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_58

/-! # Explicit rate for barrier subgradients, (7.3.19)–(7.3.21) -/

open BarrierSubgradientSchedule

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E} {f : E → ℝ}

namespace BarrierSubgradientRun

/-- The rate for runs with the prescribed steps and an upper bound on
the dual local norm along the actual iterates. -/
theorem maximalGap_le_rate (method : BarrierSubgradientRun P)
    (M ν : NNReal) [IsSelfConcordantBarrierOnWith P ν method.F]
    [HasPositiveDefiniteHessianOn P method.F]
    (hn : 1 ≤ (ν : ℝ)) (hν : 0 < (ν : ℝ))
    (hdual : ∀ i, HessianDualLocalNorm.ofPosDefMem method.F (method i).2
      (method.dualSubgradient (method i)) ≤ (M : ℝ))
    (hstep : ∀ i, (method.stepSize i : ℝ) = 1)
    (hbeta : ∀ i, (method.beta i : ℝ) = barrierSubgradientBeta M ⟨(ν : ℝ), hν⟩ i)
    (k : ℕ) :
    method.maximalGap k / (((k : ℝ) + 1 : ℝ) : EReal) ≤
      (((M : ℝ) * barrierSubgradientRelativeAccuracyDelta (ν : ℝ) k : ℝ) : EReal) := by
  let v : {x : ℝ // 0 < x} := ⟨(ν : ℝ), hν⟩
  have hM : 0 < (M : ℝ) := by
    by_contra! h
    have he := le_antisymm h M.2
    have hb := hbeta 0
    simp only [barrierSubgradientBeta, he, zero_mul] at hb
    exact (method.beta 0).2.ne' hb
  let hH : ∀ i, (hessian method.F (method i : E)).det ≠ 0 :=
    fun i => HasPositiveDefiniteHessianOn.hessian_det_ne_zero_of_mem (method i).2
  let δ := fun i => HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
    (method.iterate_hessian_isPositive i) (hH i) (method.dualSubgradient (method i))
  have hδ : ∀ i, δ i ≤ (M : ℝ) := fun i => hdual i
  have hω : ∀ i, (method.stepSize i : ℝ) * δ i < (method.beta i : ℝ) := by
    intro i
    rw [hstep, one_mul, hbeta]
    exact (hδ i).trans_lt (beta_gt hM v i)
  have hmono : ∀ i, (method.beta i : ℝ) ≤ (method.beta (i + 1) : ℝ) := by
    intro i
    rw [hbeta, hbeta]
    exact beta_mono M v (Nat.le_succ i)
  let A := method.accumulatedOmegaStarError hH hω k
  have hA : A ≤ barrierSubgradientBeta M v (k + 1) * (v : ℝ) := by
    dsimp only [A]
    rw [accumulatedOmegaStarError_def]
    apply sum_le_beta_mul_param (ν := v) hn
    intro i
    let r := Real.sqrt (((max i 1 : ℕ) : ℝ) / (v : ℝ))
    have hr : 0 < r := by
      have hi : 0 < ((max i 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < max i 1 by omega)
      exact Real.sqrt_pos_of_pos (div_pos hi v.2)
    have hδp : 0 ≤ (method.stepSize i : ℝ) * δ i := by
      apply mul_nonneg (method.stepSize i).2.le
      simp [δ]
    have hδ' : (method.stepSize i : ℝ) * δ i ≤ (M : ℝ) := by
      rw [hstep, one_mul]
      exact hδ i
    exact omegaStar_step_le hr hM (hbeta i) hδp hδ'
      ((div_lt_one (method.beta i).2).mpr (hω i))
  have hgap := method.maximalGap_upper_bound_of_one_le ν hn hH hω hmono k
  have hsum : barrierSubgradientWeightSum (fun i => (method.stepSize i : ℝ)) k =
      (k : ℝ) + 1 := by simp [barrierSubgradientWeightSum, hstep]
  dsimp only at hgap
  rw [hsum, hbeta] at hgap
  refine (EReal.div_le_div_right_of_nonneg (by exact_mod_cast
    (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)) hgap).trans ?_
  exact EReal.coe_le_coe_iff.mpr (normalized_gap_le hM v k hA (hδ 0))

end BarrierSubgradientRun

namespace DualBarrierSubgradientMethod

/-- Theorem 7.15, i.e. (7.3.20), on the open domain where the method
evaluates the barrier and its local norm. -/
theorem maximalGap_le_explicit_rate
    (method : DualBarrierSubgradientMethod P f)
    (M ν : NNReal) [IsSelfConcordantBarrierOnWith P ν method.F]
    [HasPositiveDefiniteHessianOn P method.F]
    (hn : 1 ≤ (ν : ℝ)) (hν : 0 < (ν : ℝ))
    (hdual :
      ∀ x : P,
        HessianDualLocalNorm.ofPosDefMem method.F x.2 (method.dualSubgradient x) ≤ (M : ℝ))
    (hstep : ∀ i : ℕ, (method.stepSize i : ℝ) = barrierSubgradientLambda i)
    (hbeta : ∀ i : ℕ, (method.beta i : ℝ) = barrierSubgradientBeta M ⟨(ν : ℝ), hν⟩ i)
    (k : ℕ) :
    method.maximalGap k /
      barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k ≤
      ((2 * (M : ℝ) *
          (Real.sqrt ((ν : ℝ) / ((k : ℝ) + 1)) + (ν : ℝ) / ((k : ℝ) + 1)) *
            (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((k : ℝ) + 1)))) : ℝ)) := by
  have hs : ∀ i, (method.stepSize i : ℝ) = 1 := fun i => hstep i
  have ha := method.toBarrierRun.maximalGap_le_rate M ν hn hν
    (fun i => hdual (method i)) hs hbeta k
  have hsum : barrierSubgradientWeightSum (fun i => (method.stepSize i : ℝ)) k =
      (k : ℝ) + 1 := by simp [barrierSubgradientWeightSum, hs]
  rw [hsum]
  refine ha.trans_eq ?_
  congr 1
  unfold barrierSubgradientRelativeAccuracyDelta
  ring

/-- Specialization to the interior of the closed feasible set with the
parameter bound supplied by the genuine barrier. -/
theorem maximalGap_le_explicit_rate_of_barrier
    (method : DualBarrierSubgradientMethod (interior P) f)
    (M ν : NNReal) [hB : IsSelfConcordantBarrierForWith P ν method.F]
    [HasPositiveDefiniteHessianOn (interior P) method.F]
    (hν : 0 < (ν : ℝ))
    (hdual :
      ∀ x : interior P,
        HessianDualLocalNorm.ofPosDefMem method.F x.2 (method.dualSubgradient x) ≤ (M : ℝ))
    (hstep : ∀ i : ℕ, (method.stepSize i : ℝ) = barrierSubgradientLambda i)
    (hbeta : ∀ i : ℕ, (method.beta i : ℝ) = barrierSubgradientBeta M ⟨(ν : ℝ), hν⟩ i)
    (k : ℕ) :
    method.maximalGap k /
      barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k ≤
      ((2 * (M : ℝ) *
          (Real.sqrt ((ν : ℝ) / ((k : ℝ) + 1)) + (ν : ℝ) / ((k : ℝ) + 1)) *
            (1 + Real.log (2 + (3 / 2 : ℝ) * Real.sqrt ((ν : ℝ) * ((k : ℝ) + 1)))) : ℝ)) := by
  exact method.maximalGap_le_explicit_rate M ν
    (by exact_mod_cast hB.one_le_parameter) hν hdual hstep hbeta k

end DualBarrierSubgradientMethod
