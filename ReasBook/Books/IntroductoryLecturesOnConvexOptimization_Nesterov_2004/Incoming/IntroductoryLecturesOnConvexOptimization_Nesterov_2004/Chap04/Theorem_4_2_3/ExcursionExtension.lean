/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionScheme
import ReasLib.Analysis.Calculus.Gradient.Hessian.Separable
import ReasLib.Optimization.ConditionNumber.Regularization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An auxiliary direction attaining the unit Hessian bound
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open scoped Gradient RealInnerProductSpace
open WithLp HilbertSum CubicConditioning HasLipschitzContinuousHessian CubicComparison

/-- A one-dimensional summand, equal to |t|³ / 6. -/
def auxiliary (t : ℝ) := 0*powerDistance 2 0 t + 1/2*powerDistance 3 0 t

theorem aux_bound : auxiliary ∈ C22[1] := by
  have h := combination (QuadraticDistance.bound (0:ℝ)) (powerDistance_three_mem_C22 (0:ℝ))
    0 (1/2)
  rw [show ‖(0:ℝ)‖₊*0+‖(1/2:ℝ)‖₊*2=1 by apply NNReal.eq; simp] at h
  exact h

theorem aux_gradient : ∇ auxiliary 0 = 0 := by
  unfold auxiliary
  rw [gradient_combination (QuadraticDistance.bound _) (powerDistance_three_mem_C22 _)]
  simp [(hasGradientAt_powerDistance (by norm_num : (2:ℝ) ≤ 3) (0:ℝ) 0).gradient]

theorem aux_convex : ConvexOn ℝ Set.univ auxiliary :=
  ((power_convex 0 (le_refl (2:ℝ))).smul (le_refl (0:ℝ))).add
    ((power_convex 0 (by norm_num : (2:ℝ) ≤ 3)).smul (by norm_num : (0:ℝ) ≤ 1/2))

theorem aux_min (t : ℝ) : auxiliary 0 ≤ auxiliary t := by
  simp only [auxiliary,powerDistance_apply]
  norm_num

theorem aux_change : hessian auxiliary 1 1 - hessian auxiliary 0 1 = 1 := by
  unfold auxiliary
  rw [hessian_combination (QuadraticDistance.bound _) (powerDistance_three_mem_C22 _),
    hessian_combination (QuadraticDistance.bound _) (powerDistance_three_mem_C22 _),
    hessian_powerDistance_three,hessian_powerDistance_three]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Extra (E : Type*) := WithLp 2 (E × ℝ)

def liftPoint : E →L[ℝ] Extra E :=
  (prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ E ℝ)

@[simp] theorem lift_left (u : E) : (liftPoint u).fst = u := rfl
@[simp] theorem lift_right (u : E) : (liftPoint u).snd = 0 := rfl
@[simp] theorem lift_norm (u : E) : ‖liftPoint u‖ = ‖u‖ := norm_toLp_fst 2 E ℝ u

def liftObjective (f : E → ℝ) := separate f auxiliary

@[simp] theorem lift_value (f : E → ℝ) (x : E) : liftObjective f (liftPoint x) = f x := by
  simp [liftObjective,separate,auxiliary,powerDistance_apply]

variable {f : E → ℝ} {z : E}

theorem lift_min (hz : IsMinOn f Set.univ z) :
    IsMinOn (liftObjective f) Set.univ (liftPoint z) := by
  intro y _
  exact add_le_add (hz (Set.mem_univ y.fst)) (aux_min y.snd)

theorem lift_convex (hc : ConvexOn ℝ Set.univ f) : ConvexOn ℝ Set.univ (liftObjective f) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h := add_le_add (hc.2 (Set.mem_univ x.fst) (Set.mem_univ y.fst) ha hb hab)
    (aux_convex.2 (Set.mem_univ x.snd) (Set.mem_univ y.snd) ha hb hab)
  rw [add_add_add_comm,← smul_add,← smul_add] at h
  exact h

variable [CompleteSpace E]

theorem lift_bound (hf : f ∈ C22[1]) : liftObjective f ∈ C22[1] :=
  HilbertSum.lipschitz hf aux_bound

theorem lift_witness (hf : f ∈ C22[1]) (z : E) :
    ∃ u : Extra E, ‖u‖ = 1 ∧
      (hessian (liftObjective f) (liftPoint z+u) - hessian (liftObjective f) (liftPoint z)) u = u := by
  let u : Extra E := toLp 2 (0,1)
  refine ⟨u,(norm_toLp_snd 2 E ℝ 1).trans norm_one,?_⟩
  rw [sub_apply,liftObjective,hessian_separate hf.contDiff aux_bound.contDiff,
    hessian_separate hf.contDiff aux_bound.contDiff]
  apply (prodContinuousLinearEquiv 2 ℝ E ℝ).injective
  apply Prod.ext
  · change hessian f (z+0) 0 - hessian f z 0 = 0
    simp
  change hessian auxiliary (0+1) 1 - hessian auxiliary 0 1 = 1
  rw [zero_add,aux_change]

theorem lift_grad (hf : f ∈ C22[1]) (x : E) :
    ∇ (liftObjective f) (liftPoint x) = liftPoint (∇ f x) := by
  rw [liftObjective,gradient_separate hf.contDiff aux_bound.contDiff]
  simp only [lift_left,lift_right,aux_gradient]
  rfl

theorem lift_force (hf : f ∈ C22[1]) (x u : E) (ρ : ℝ) :
    force (hessian (liftObjective f) (liftPoint x)) ρ (liftPoint u) =
    liftPoint (force (hessian f x) ρ u) := by
  rw [force,force,liftObjective,hessian_separate hf.contDiff aux_bound.contDiff,
    lift_norm,lift_left,lift_left,lift_right,lift_right,map_zero,map_add,map_smul]
  rfl

omit [CompleteSpace E] in
theorem lift_mix (k : ℕ) (x s : E) :
    mix k (liftPoint x) (liftPoint s) = liftPoint (mix k x s) := by
  simp only [mix,inverseRadial,lift_norm,map_add,map_smul]

theorem Orbit.lift {x s : ℕ → E} (o : Orbit f x s) (hf : f ∈ C22[1]) :
    Orbit (liftObjective f) (fun i => liftPoint (x i)) (fun i => liftPoint (s i)) := by
  refine ⟨by rw [o.start,map_zero],?_,by rw [o.initial,map_zero],?_,?_⟩
  · have h := congrArg liftPoint o.first
    rw [← lift_force hf,← lift_grad hf,map_sub,map_zero] at h
    exact h
  · intro k hk
    rw [lift_mix,← map_sub,lift_force hf,lift_grad hf,o.next k hk]
  intro k hk
  rw [o.update k hk,map_sub,map_smul,lift_grad hf]

end AcceleratedCubic.Excursion
