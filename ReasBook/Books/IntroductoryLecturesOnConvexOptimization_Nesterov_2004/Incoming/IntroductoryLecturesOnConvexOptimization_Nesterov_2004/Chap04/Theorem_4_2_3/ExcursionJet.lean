/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The normalized equations for one planar cubic Newton step
-/

noncomputable section

namespace AcceleratedCubic.Excursion

/-- Coordinate derivatives, in the order used by the model equation. -/
structure Jet where
  gx : ℝ
  gy : ℝ
  xx : ℝ
  xy : ℝ
  yy : ℝ

structure Displacement where
  dx : ℝ
  dy : ℝ
  d : ℝ

structure Jet.Solves (J : Jet) (u : Displacement) : Prop where
  nonneg : 0 ≤ u.d
  size : u.d^2 = u.dx^2 + u.dy^2
  row₁ : (J.xx+u.d)*u.dx + J.xy*u.dy = J.gx
  row₂ : J.xy*u.dx + (J.yy+u.d)*u.dy = J.gy

/-- The first jets in the region where the narrow perturbation vanishes. -/
structure Jet.Tube (J : Jet) (χ y v : ℝ) : Prop where
  convex : 0 ≤ J.xx
  drift : |J.gx| ≤ 0.000000000001*v^2
  transverse : |J.gy - χ*y - 0.48*|y| *y| ≤ 0.0000000001*v^2
  cross : |J.xy| ≤ 0.0000000001*v
  stiff : |J.yy - χ - 0.96*(|y|)| ≤ 0.0000000001*v

namespace Jet

variable {J : Jet} {u : Displacement}

theorem Solves.horizontal (s : J.Solves u) (hx : 0 ≤ J.xx) :
    u.d * |u.dx| ≤ |J.gx| + |J.xy| * |u.dy| := by
  have h : (J.xx+u.d)*|u.dx| ≤ |J.gx| + |J.xy| * |u.dy| := by
    rw [← abs_mul,← abs_of_nonneg (add_nonneg hx s.nonneg),← abs_mul]
    rw [show (J.xx+u.d)*u.dx = J.gx-J.xy*u.dy from by linarith only [s.row₁]]
    exact abs_sub _ _
  linarith only [h,mul_nonneg hx (abs_nonneg u.dx)]

theorem Solves.vertical (s : J.Solves u) (hy : 0 ≤ J.yy) :
    u.d * |u.dy| ≤ |J.gy| + |J.xy| * |u.dx| := by
  exact Solves.horizontal (J:=⟨J.gy,J.gx,J.yy,J.xy,J.xx⟩) (u:=⟨u.dy,u.dx,u.d⟩)
    ⟨s.nonneg,by dsimp; rw [s.size,add_comm],by dsimp; rw [add_comm,s.row₂],
      by dsimp; rw [add_comm,s.row₁]⟩ hy

theorem Solves.first_le (s : J.Solves u) : |u.dx| ≤ u.d := by
  apply le_of_sq_le_sq _ s.nonneg
  rw [sq_abs,s.size]
  linarith only [sq_nonneg u.dy]

theorem Solves.second_le (s : J.Solves u) : |u.dy| ≤ u.d := by
  apply le_of_sq_le_sq _ s.nonneg
  rw [sq_abs,s.size]
  linarith only [sq_nonneg u.dx]

theorem Solves.side (s : J.Solves u) {v : ℝ} (hv : 0 < v)
    (hx : 0 ≤ J.xx) (hg : |J.gx| ≤ 0.000000000001*v^2)
    (hj : |J.xy| ≤ 0.0000000001*v) :
    |u.dx| ≤ 0.000002*v := by
  by_contra! hc
  have hu := lt_of_lt_of_le hc s.first_le
  have hi := mul_le_mul_of_nonneg_left hu.le hv.le
  linarith only [s.horizontal hx,hg,mul_le_mul_of_nonneg_right hj (abs_nonneg u.dy),
    mul_le_mul_of_nonneg_left s.second_le hv.le,hi,
    mul_le_mul_of_nonneg_left hc.le s.nonneg,sq_pos_of_pos hv]

end Jet

variable {v ε α χ χ₀ : ℝ}

theorem abs_sign (hs : ε^2 = 1) : |ε| = 1 := by
  apply le_antisymm
  · exact le_of_sq_le_sq (by rw [sq_abs,hs,one_pow]) zero_le_one
  exact le_of_sq_le_sq (by rw [sq_abs,hs,one_pow]) (abs_nonneg _)

theorem cancel_sign (hs : ε^2 = 1) {a b : ℝ} (h : ε*a = b) : a = ε*b := by
  rw [← h,← mul_assoc,← sq,hs,one_mul]

/-- Signs and normalization in an exact, two-dimensional Newton step. -/
theorem from_jet {J : Jet} {u : Displacement}
    (hv : 0 < v) (hc : 0 < χ) (hs : ε^2=1) (ha : 0.96 ≤ α ∧ α ≤ 2.2)
    (hc' : |χ₀ - χ| ≤ 0.00000001*χ)
    (s : J.Solves u) (q : J.Tube χ₀ (ε*α*v) v) :
    ∃ k e, Model α (v/χ) (u.d/v) (u.dx/v) (ε*u.dy/v) (χ₀/χ) k e
      ((α*v-ε*u.dy)*χ/v^2) := by
  have hv' := hv.ne'
  have hc'' := hc.ne'
  have ha' : 0 ≤ α := by linarith only [ha.1]
  have hu : |ε*α*v| = α*v := by
    rw [abs_mul,abs_mul,abs_sign hs,abs_of_nonneg ha',abs_of_pos hv,one_mul]
  have hne : |ε*u.dy/v| = |u.dy| /v := by
    rw [abs_div,abs_mul,abs_sign hs,one_mul,abs_of_pos hv]
  let r := J.gy - χ₀*(ε*α*v) - 0.48*|ε*α*v| *(ε*α*v)
  let e := ε * (J.xy*u.dx-r) / v^2
  refine ⟨(J.yy-χ₀)/v,e,div_pos hv hc,ha,div_nonneg s.nonneg hv.le,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [div_pow,s.size,add_div,div_pow,div_pow,mul_pow,hs,one_mul]
  · rw [hne,abs_div,abs_of_pos hv]
    field_simp
    linarith only [s.horizontal q.convex,q.drift,
      mul_le_mul_of_nonneg_right q.cross (abs_nonneg u.dy)]
  · rw [div_sub_one hc'',abs_div,abs_of_pos hc]
    exact (div_le_iff₀ hc).mpr hc'
  · rw [div_sub' hv',abs_div,abs_of_pos hv]
    apply (div_le_iff₀ hv).mpr
    have h := q.stiff
    rw [hu] at h
    rw [show v * (0.96 * α) = 0.96 * (α*v) by ring]
    exact h
  · unfold e
    rw [abs_div,abs_mul,abs_sign hs,one_mul,abs_of_pos (sq_pos_of_pos hv),abs_div,abs_of_pos hv]
    apply (div_le_iff₀ (sq_pos_of_pos hv)).mpr
    have hr : |r| ≤ 0.0000000001*v^2 := q.transverse
    have hex := abs_sub (J.xy*u.dx) r
    rw [abs_mul] at hex
    rw [show 0.0000000001*(1+|u.dx| /v)*v^2 =
        0.0000000001*(v^2+|u.dx| *v) by field_simp]
    linarith only [hex,hr,mul_le_mul_of_nonneg_right q.cross (abs_nonneg u.dx)]
  · unfold e r
    rw [hu,← s.row₂]
    field_simp
    linarith only [congrArg (· * (α*v*χ₀ + 0.48*α^2*v^2)) hs]
  · field_simp
    ring

/-- The gradient at the new point, after the displacement is fixed. -/
theorem after_jet {J : Jet} {z d x p c k e : ℝ}
    (hv : 0 < v) (hc : 0 < χ) (hs : ε^2=1)
    (hc' : |χ₀ - χ| ≤ 0.00000001*χ)
    (h : Model α (v/χ) d x p c k e z)
    (q : J.Tube χ₀ (ε*(z*v^2/χ)) v) :
    Vertical (v/χ) α z (1.5*ε*J.gy/v^2) := by
  have ha : |ε*(z*v^2/χ)| = z*v^2/χ := by
    rw [abs_mul,abs_sign hs,one_mul, abs_of_nonneg (div_nonneg
      (mul_nonneg h.z_nonneg (sq_nonneg _)) hc.le)]
  refine h.vertical (g:=χ₀/χ) ?_ ?_
  · rw [div_sub_one hc.ne',abs_div,abs_of_pos hc]
    exact (div_le_iff₀ hc).mpr hc'
  have hq := q.transverse
  rw [ha] at hq
  rw [show 1.5*ε*J.gy/v^2-1.5*(χ₀/χ*z+0.48*(v/χ)^2*z^2) =
      1.5*ε*(J.gy-χ₀*(ε*(z*v^2/χ))-0.48*(z*v^2/χ)*(ε*(z*v^2/χ)))/v^2 by
        field_simp
        linarith only [congrArg (· * (1.5*χ₀*χ*z*v^2+0.72*z^2*v^4)) hs],
    abs_div,abs_of_pos (sq_pos_of_pos hv),abs_mul,abs_mul,abs_sign hs,abs_of_pos
      (show (0:ℝ) < 1.5 by norm_num)]
  apply (div_le_iff₀ (sq_pos_of_pos hv)).mpr
  linarith only [hq,sq_nonneg v]

end AcceleratedCubic.Excursion
