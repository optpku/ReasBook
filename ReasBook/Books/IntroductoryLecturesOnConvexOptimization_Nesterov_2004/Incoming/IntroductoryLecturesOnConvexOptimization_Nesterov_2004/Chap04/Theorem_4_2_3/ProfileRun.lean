/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileRegular
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileFlight
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionMapping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An actual trajectory obtained by minimizing the cubic models
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace
open CubicComparison

def point (s : State) := pair s.X s.Y
def momentum (s : State) := pair s.U s.V
def axial : Plane := pair 1 0
def sample (s : State) := point s + inverseRadial (momentum s) - axial

@[simp] theorem point_zero (s : State) : point s 0 = s.X := rfl
@[simp] theorem point_one (s : State) : point s 1 = s.Y := rfl
@[simp] theorem momentum_zero (s : State) : momentum s 0 = s.U := rfl
@[simp] theorem momentum_one (s : State) : momentum s 1 = s.V := rfl
@[simp] theorem axial_zero : axial 0 = 1 := rfl
@[simp] theorem axial_one : axial 1 = 0 := rfl

theorem sample_eq (s : State) : sample s = pair s.bx s.byCoord := by
  have he : Real.sqrt ‖momentum s‖ = s.rad := by
    rw [norm_radius,State.rad,momentum_zero,momentum_one,radius]
  unfold sample inverseRadial
  rw [he]
  apply two <;> simp [State.bx,State.sx,State.byCoord,State.sy,div_eq_inv_mul]

def mapTwo : CubicRegularizationMapping object 2 :=
  modelChoice unit_lipschitz convex (by norm_num)

theorem choose_force (x : Plane) : force (hessian object x) 1 (x-mapTwo x) = grad x := by
  simpa only [show (2:ℝ)/2=1 by norm_num,gradient_eq] using model_force mapTwo regular x

def record (x s : Plane) : State := ⟨x 0,x 1,s 0,s 1⟩

@[simp] theorem point_record (x s : Plane) : point (record x s) = x := pair_eq _
@[simp] theorem momentum_record (x s : Plane) : momentum (record x s) = s := pair_eq _

def successor (s : State) : State :=
  let x := mapTwo (sample s)
  record x (momentum s - (1.5:ℝ) • grad x)

theorem point_next (s : State) : point (successor s) = mapTwo (sample s) := point_record _ _

theorem momentum_next (s : State) :
    momentum (successor s) = momentum s - (1.5:ℝ) • grad (point (successor s)) := by
  rw [point_next]
  exact momentum_record _ _

def disp (x : Plane) : Displacement := ⟨x 0,x 1,‖x‖⟩

theorem solve (p u : Plane) (he : force (hessian object p) 1 u = grad p) :
    (jet p).Solves (disp u) := by
  rw [force,hessian_eq,mat,grad] at he
  have h₀ := congrArg (fun z : Plane => z 0) he
  have h₁ := congrArg (fun z : Plane => z 1) he
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,matrix_first,matrix_second,
    one_mul,pair₀,pair₁] at h₀ h₁
  exact ⟨norm_nonneg _,norm_sq u,by dsimp [disp]; linarith only [h₀],
    by dsimp [disp]; linarith only [h₁]⟩

theorem move (s : State) :
    Move field s (successor s) (disp (sample s - point (successor s))) := by
  have h := solve (sample s) (sample s-point (successor s))
    (by rw [point_next]; exact choose_force _)
  have hu := momentum_next s
  have h₀ := congrArg (fun z : Plane => z 0) hu
  have h₁ := congrArg (fun z : Plane => z 1) hu
  simp [grad,jet] at h₀ h₁
  refine ⟨?_,?_,?_,h₀,h₁⟩
  · rw [sample_eq] at h ⊢
    exact h
  · rw [sample_eq]
    simp [disp]
  rw [sample_eq]
  simp [disp]

def run : ℕ → State
  | 0 => start
  | i+1 => successor (run i)

theorem run_exceeds : ∃ i, 14 < 27*object (point (run i)) :=
  exceeds (s:=run) rfl (fun i => ⟨_,move (run i)⟩)

end Profile

end AcceleratedCubic.Excursion
