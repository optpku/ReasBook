/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two coordinates and the signed transverse amplitude
-/

noncomputable section

namespace AcceleratedCubic.Excursion

/-- The two coordinates of the iterate and of the dual accumulator. -/
structure State where
  X : ℝ
  Y : ℝ
  U : ℝ
  V : ℝ

namespace State

def rad (p : State) := Real.sqrt (Real.sqrt (p.U^2+p.V^2))
def sx (p : State) := p.U / p.rad
def sy (p : State) := p.V / p.rad
def bx (p : State) := p.X + p.sx - 1
def byCoord (p : State) := p.Y + p.sy

theorem rad_nonneg (p : State) : 0 ≤ p.rad := Real.sqrt_nonneg _

theorem sq (p : State) : p.rad^4 = p.U^2+p.V^2 := by
  unfold rad
  rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem axis (p : State) (hV : p.V = 0) (hU : 0 ≤ p.U) :
    p.rad = Real.sqrt p.U ∧ p.sx = Real.sqrt p.U ∧ p.sy = 0 := by
  have h : p.rad = Real.sqrt p.U := by
    simp only [rad,hV,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
      Real.sqrt_sq hU]
  refine ⟨h, ?_, by simp [sy,hV]⟩
  rw [sx,h]
  rcases hU.eq_or_lt with hu|hu
  · simp [← hu]
  exact (div_eq_iff (Real.sqrt_pos.2 hu).ne').mpr (by rw [← pow_two,Real.sq_sqrt hU])

end State

/-- One update with interpolation offset (1,0) and dual multiplier 3/2. -/
structure Move (f : ℝ → ℝ → Jet) (p q : State) (u : Displacement) : Prop where
  solve : (f p.bx p.byCoord).Solves u
  x : q.X = p.bx-u.dx
  y : q.Y = p.byCoord-u.dy
  u : q.U = p.U - 1.5*(f q.X q.Y).gx
  v : q.V = p.V - 1.5*(f q.X q.Y).gy

structure Phase (p : State) (ε v : ℝ) : Prop where
  pos : 0 < v
  sign : ε^2 = 1
  dual : p.V = ε*v^2

variable {p q : State} {v ε χ χ' α E : ℝ}

namespace Phase

variable (s : Phase p ε v)
include s

theorem power : p.rad^4 = p.U^2+v^4 := by
  rw [p.sq,s.dual,mul_pow,s.sign]
  ring

theorem lower : v ≤ p.rad := by
  apply le_of_sq_le_sq _ p.rad_nonneg
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul,← pow_mul,show 2*2 = 4 by norm_num,s.power]
  linarith only [sq_nonneg p.U]

theorem nonzero : 0 < p.rad := s.pos.trans_le s.lower

theorem small (h : |p.U| ≤ 0.08*v^2) : 0.9984 ≤ v/p.rad ∧ v/p.rad ≤ 1 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hu
  have hv := s.pos
  have hr := s.nonzero
  refine ⟨(le_div_iff₀ hr).mpr ?_,(div_le_iff₀ hr).mpr (by simpa using s.lower)⟩
  apply le_of_sq_le_sq _ hv.le
  apply le_of_sq_le_sq _ (sq_nonneg _)
  linarith only [hu,s.power,pow_pos hv 4]

theorem x_bound (h : |p.U| ≤ 0.08*v^2) : |p.sx| ≤ 0.08*v := by
  rw [State.sx,abs_div,abs_of_pos s.nonzero]
  apply (div_le_iff₀ s.nonzero).mpr
  linarith only [h,mul_le_mul_of_nonneg_left s.lower s.pos.le]

theorem form : p.sy = ε*(v/p.rad)*v := by
  rw [State.sy,s.dual]
  ring

theorem height (hy : p.Y = -ε*(E*(v/χ))*v) :
    p.byCoord = ε*(v/p.rad-E*(v/χ))*v := by
  rw [State.byCoord,hy,s.form]
  ring

theorem input (hu : |p.U| ≤ 0.08*v^2) (ht : v/χ ≤ 0.0205)
    (hc : 0 < χ) (hE : 1.2 ≤ E) (he : E ≤ 1.36) :
    Turn (v/χ) (v/p.rad-E*(v/χ)) := by
  have hp := div_pos s.pos hc
  exact ⟨hp,ht,by linarith only [(s.small hu).1,mul_le_mul_of_nonneg_right he hp.le],
    by linarith only [(s.small hu).2,mul_le_mul_of_nonneg_right hE hp.le]⟩

theorem next {m : ℝ} (hm : 1 < m) (hq : q.V = p.V-ε*v^2*m) :
    Phase q (-ε) (v*Real.sqrt (m-1)) := by
  have h := sub_pos.mpr hm
  exact ⟨mul_pos s.pos (Real.sqrt_pos.mpr h),by rw [neg_sq,s.sign],
    by rw [hq,s.dual,mul_pow,Real.sq_sqrt h.le]; ring⟩

end Phase

/-- Data at a transition between two curvatures. -/
structure Passage (p q : State) (χ χ' ε v α z m : ℝ) : Prop where
  ratio : 0.99999999 ≤ χ'/χ ∧ χ'/χ ≤ 1.00000001
  law : Vertical (v/χ) α z m
  drift : 0.67 ≤ p.X-q.X ∧ p.X-q.X ≤ 1.34
  height : q.Y = ε*(z*v^2/χ)
  force : q.V = p.V - ε*v^2*m

namespace Passage

variable {z m : ℝ} (h : Passage p q χ χ' ε v α z m)

include h

theorem new_height (hc : 0 < χ) (hc' : 0 < χ') (hm : 1 < m) :
    q.Y = -(-ε)*((χ'/χ*z/(m-1))*(v*Real.sqrt (m-1)/χ'))*(v*Real.sqrt (m-1)) := by
  have hl := sub_pos.mpr hm
  rw [h.height,neg_neg]
  field_simp
  rw [Real.sq_sqrt hl.le]

omit h in
theorem scale (hc' : 0 < χ') (hm : 1 < m) :
    (v*Real.sqrt (m-1)/χ'*(χ'/χ))^2 = (v/χ)^2*(m-1) := by
  have hl := sub_pos.mpr hm
  rw [div_mul_div_cancel₀ hc'.ne',div_pow,mul_pow,Real.sq_sqrt hl.le]
  ring

end Passage

end AcceleratedCubic.Excursion
