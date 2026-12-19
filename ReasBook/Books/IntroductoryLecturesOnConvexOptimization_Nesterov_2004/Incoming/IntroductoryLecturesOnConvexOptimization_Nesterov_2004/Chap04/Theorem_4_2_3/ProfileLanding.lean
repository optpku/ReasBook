/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileAxis
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionScheme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact identities after reaching the magnified window
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace
open CubicComparison

structure Landing where
  M : ℕ
  J : ℝ
  c : ℝ
  η : ℝ
  x : ℕ → Plane
  S : ℕ → Plane
  pos : 0 < J
  clock : (M:ℝ) = 3*J
  center : 0 ≤ c
  small : 0 ≤ η
  steps : Orbit (scaled J c η) x S
  landed : zoom J c (x M) = point start

namespace Landing

def ratio (t : ℝ) (i : ℕ) : ℝ := 3 + i*t

def alpha (t : ℝ) (i : ℕ) := 3 / ratio t (i+3)

def beta (t : ℝ) (i : ℕ) := ratio t (i+1)*ratio t (i+2)/6

def volume (t : ℝ) (i : ℕ) := ratio t i * ratio t (i+1) * ratio t (i+2)

variable (l : Landing)

def P (i : ℕ) := zoom l.J l.c (l.x (l.M+i))
def U (i : ℕ) := l.S (l.M+i)
def Y (i : ℕ) := zoom l.J l.c (mix (l.M+i) (l.x (l.M+i)) (l.U i))

theorem time_pos (i : ℕ) : 1 ≤ l.M+i := by
  have he : 0 < (l.M:ℝ) := by rw [l.clock]; have := l.pos; positivity
  have : 0 < l.M := by exact_mod_cast he
  omega

theorem ratio_eq (i : ℕ) : ratio l.J⁻¹ i = ((l.M:ℝ)+i)/l.J := by
  have := l.pos
  rw [ratio,l.clock]
  field_simp

theorem alpha_eq (i : ℕ) :
    alpha l.J⁻¹ i = 3*l.J/(((l.M+i:ℕ):ℝ)+3) := by
  rw [alpha,l.ratio_eq,div_div_eq_mul_div]
  push_cast
  ring

theorem beta_eq (i : ℕ) :
    beta l.J⁻¹ i = weight (l.M+i)/3*(l.J^2)⁻¹ := by
  rw [beta,l.ratio_eq,l.ratio_eq,weight]
  push_cast
  ring

theorem volume_eq (i : ℕ) :
    volume l.J⁻¹ i = ((l.M+i:ℕ):ℝ)*(((l.M+i:ℕ):ℝ)+1)*(((l.M+i:ℕ):ℝ)+2)*(l.J^3)⁻¹ := by
  rw [volume,l.ratio_eq,l.ratio_eq,l.ratio_eq]
  push_cast
  ring

theorem sample_eq (i : ℕ) :
    l.Y i = l.P i + alpha l.J⁻¹ i •
      (inverseRadial (l.U i) - l.c • axial - l.J⁻¹ • l.P i) := by
  rw [Y,P,l.alpha_eq,zoom,zoom,inv_smul_smul₀ l.pos.ne',mix]
  have ht : 0 ≤ ((l.M+i:ℕ):ℝ) := by positivity
  generalize ((l.M+i:ℕ):ℝ) = t at ht ⊢
  rw [show t/(t+3) = 1-3/(t+3) by field_simp; ring]
  module

theorem newton (i : ℕ) :
    force (hessian object (l.Y i)) 1 (l.Y i-l.P (i+1)) =
      grad (l.Y i) + l.η • axial := by
  have hn := l.steps.next (l.M+i) (l.time_pos i)
  rw [scaled_hessian l.pos,scaled_grad l.pos] at hn
  let y := mix (l.M+i) (l.x (l.M+i)) (l.U i)
  change force _ 1 (y-l.x (l.M+i+1)) = (l.J^2)⁻¹ • (grad (l.Y i) + l.η • axial) at hn
  replace hn := congrArg (fun z : Plane => l.J^2 • z) hn
  rw [smul_inv_smul₀ (pow_ne_zero 2 l.pos.ne')] at hn
  refine Eq.trans ?_ hn
  have hz : l.Y i-l.P (i+1) = l.J • (y-l.x (l.M+i+1)) := zoom_sub l.J l.c y _
  rw [hz,force,force,map_smul,norm_smul,Real.norm_of_nonneg l.pos.le,smul_apply,
    smul_add,smul_smul,smul_smul,smul_smul]
  rw [show l.J^2*l.J⁻¹=l.J by have := l.pos; field_simp]
  change _ = l.J • (hessian object (l.Y i) (y-l.x (l.M+i+1))) + _
  congr 2
  ring

theorem dual_eq (i : ℕ) :
    l.U (i+1) = l.U i - beta l.J⁻¹ i • (grad (l.P (i+1)) + l.η • axial) := by
  rw [U,← Nat.add_assoc,l.steps.update _ (l.time_pos i),scaled_grad l.pos,smul_smul,← l.beta_eq]
  rfl

end Landing

end Profile

end AcceleratedCubic.Excursion
