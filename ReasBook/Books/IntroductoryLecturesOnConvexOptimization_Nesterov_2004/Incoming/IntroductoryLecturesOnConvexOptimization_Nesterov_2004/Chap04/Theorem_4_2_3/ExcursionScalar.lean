/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stable range for the oscillating transverse component
-/

noncomputable section

namespace AcceleratedCubic.Excursion

variable {t α z m g : ℝ}

/-- Normalized vertical component of the Newton equation. -/
def poly (α t z : ℝ) : ℝ := 1.48*α^2 - 2.96*α*t*z + t^2*z^2 - z

structure Vertical (t α z m : ℝ) : Prop where
  range : 0 ≤ z ∧ z ≤ 20
  model : |poly α t z| ≤ 0.00001
  step : |m - 1.5*(z + 0.48*t^2*z^2)| ≤ 0.00001

theorem poly_decreasing (ht : 0 ≤ t) (ht' : t ≤ 0.0205)
    (hα : 0.96 ≤ α) {x y : ℝ}
    (hx : x ≤ 20) (hy : y ≤ 20) (h : x ≤ y) :
    poly α t y ≤ poly α t x := by
  have hu : t * (x+y) ≤ 2.96 * α := by
    linarith only [mul_le_mul_of_nonneg_left hx ht,
      mul_le_mul_of_nonneg_left hy ht,ht',hα]
  unfold poly
  linarith only [h,mul_le_mul_of_nonneg_right hu (mul_nonneg ht (sub_nonneg.mpr h))]

theorem poly_increasing (ht : 0 ≤ t) (ht' : t ≤ 0.0205)
    (hz : z ≤ 20) {a b : ℝ} (ha : 0.96 ≤ a) (hab : a ≤ b) :
    poly a t z ≤ poly b t z := by
  have h : 0 ≤ a+b-2*t*z := by
    linarith only [ha,hab,mul_le_mul_of_nonneg_left hz ht,ht']
  unfold poly
  linarith only [mul_nonneg h (sub_nonneg.mpr hab)]

theorem Vertical.lower (h : Vertical t α z m)
    (ht : 0 ≤ t) (ht' : t ≤ 0.0205)
    {a x : ℝ} (ha : 0.96 ≤ a) (ha' : a ≤ α) (hx : x ≤ 20)
    (hp : 0.00001 < poly a t x) : x ≤ z := by
  by_contra! hz
  exact hp.not_ge ((poly_increasing ht ht' hx ha ha').trans
    ((poly_decreasing ht ht' (ha.trans ha') h.range.2 hx hz.le).trans
      (abs_le.mp h.model).2))

theorem Vertical.upper (h : Vertical t α z m)
    (ht : 0 ≤ t) (ht' : t ≤ 0.0205) (ha : 0.96 ≤ α)
    {a x : ℝ} (ha' : α ≤ a) (hx : x ≤ 20)
    (hp : poly a t x < -0.00001) : z ≤ x := by
  by_contra! hz
  exact hp.not_ge ((abs_le.mp h.model).1.trans
    ((poly_decreasing ht ht' ha hx h.range.2 hz.le).trans
      (poly_increasing ht ht' hx ha ha')))

private theorem floor_small (_ht : 0 ≤ t) (hu : t ≤ 0.018) :
    0.00001 < poly (0.9984 - 1.36*t) t 1.3348 := by
  have h : 0 ≤ 0.018-t := sub_nonneg.mpr hu
  unfold poly
  linarith only [h,sq_nonneg (0.018-t)]

private theorem floor_large (ht : 0.018 ≤ t) (hu : t ≤ 0.0205) :
    0.00001 < poly (0.9984 - 1.36*t) t (1.3348-8*(t-0.018)) := by
  let u := t-0.018
  have he : t = u+0.018 := by unfold u; ring
  have hp : 0 ≤ u := sub_nonneg.mpr ht
  have hq : 0 ≤ 0.0025 - u := by unfold u; linarith
  unfold poly
  rw [he]
  linarith only [hp,pow_nonneg hp 2,pow_nonneg hp 4,mul_nonneg (sq_nonneg u) hq]

private theorem cap (ht : 0 ≤ t) (hu : t ≤ 0.0205) :
    poly (1 - 1.2*t) t (1.331+7.5*(0.0205-t)) < -0.00001 := by
  have h := sub_nonneg.mpr hu
  unfold poly
  linarith only [ht,h,sq_nonneg t,pow_nonneg ht 3,mul_nonneg ht h,
    mul_nonneg (sq_nonneg t) h,mul_nonneg (pow_nonneg ht 3) h]

theorem Vertical.response (h : Vertical t α z m) (ht : 0 ≤ t)
    (ht' : t ≤ 0.0205) (hz : z ≤ 1.49) :
    1.5*z - 0.00001 ≤ m ∧ m ≤ 1.5*z + 0.0008 := by
  have hq := pow_le_pow_left₀ (mul_nonneg ht h.range.1)
    (mul_le_mul ht' hz h.range.1 (by norm_num)) 2
  constructor
  · linarith only [(abs_le.mp h.step).1,mul_nonneg (sq_nonneg t) (sq_nonneg z)]
  linarith only [(abs_le.mp h.step).2,hq]

structure Turn (t α : ℝ) : Prop where
  pos : 0 < t
  top : t ≤ 0.0205
  lo : 0.9984-1.36*t ≤ α
  hi : α ≤ 1-1.2*t

theorem Turn.alpha (j : Turn t α) : 0.96 ≤ α := by
  linarith only [j.lo,j.top]

theorem Vertical.top (h : Vertical t α z m) (j : Turn t α) :
    z ≤ 1.331+7.5*(0.0205-t) :=
  h.upper j.pos.le j.top j.alpha j.hi (by linarith only [j.pos]) (cap j.pos.le j.top)

theorem Vertical.early (h : Vertical t α z m) (j : Turn t α)
    (hs : t ≤ 0.018) : 1.3348 ≤ z :=
  h.lower j.pos.le j.top (by linarith only [j.top]) j.lo (by norm_num)
    (floor_small j.pos.le hs)

theorem Vertical.late (h : Vertical t α z m) (j : Turn t α)
    (hl : 0.018 ≤ t) : 1.3348-8*(t-0.018) ≤ z :=
  h.lower j.pos.le j.top (by linarith only [j.top]) j.lo (by linarith)
    (floor_large hl j.top)

theorem Vertical.wide (h : Vertical t α z m) (j : Turn t α) :
    1.3148 ≤ z ∧ z ≤ 1.49 := by
  refine ⟨?_, by linarith only [h.top j,j.pos]⟩
  rcases le_total t 0.018 with k|k
  · linarith only [h.early j k]
  linarith only [h.late j k,j.top]

theorem Vertical.turn (h : Vertical t α z m)
    (ht : 0 ≤ t) (ht' : t ≤ 0.0205) (hz : 1.3148 ≤ z) (hz' : z ≤ 1.49)
    (hg : 1 ≤ g) (hg' : g ≤ 1.00000001) :
    1 < m ∧ 1.2*(m-1) ≤ z*g ∧ z*g ≤ 1.36*(m-1) := by
  obtain ⟨h₁,h₂⟩ := h.response ht ht' hz'
  have hn := h.range.1
  exact ⟨by linarith,
    by linarith only [h₂,hz',mul_le_mul_of_nonneg_left hg hn],
    by linarith only [h₁,hz,mul_le_mul_of_nonneg_left hg' hn]⟩

theorem Vertical.small (h : Vertical t α z m) (j : Turn t α)
    (hs : t ≤ 0.018) (hg : 1 ≤ g) (hg' : g ≤ 1.00000001) :
    (1.001*t*g)^2 ≤ t^2*(m-1) := by
  have hm : (1.001*g)^2 ≤ m-1 := by
    have h₁ := (h.response j.pos.le j.top (h.wide j).2).1
    linarith only [h₁,h.early j hs,pow_le_pow_left₀ (show 0 ≤ g by linarith) hg' 2]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

theorem Vertical.large (h : Vertical t α z m) (j : Turn t α)
    (hl : 0.018 ≤ t) (hg : 1 ≤ g) (hg' : g ≤ 1.00000001) :
    (0.018*g)^2 ≤ t^2*(m-1) := by
  have hm : 1.00219-12*(t-0.018) ≤ m-1 := by
    linarith only [h.late j hl,(h.response j.pos.le j.top (h.wide j).2).1]
  have hp : 0 ≤ 1.00219*(t+0.018) - 12*t^2 := by
    linarith only [j.pos,pow_le_pow_left₀ j.pos.le j.top 2]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t),
    mul_nonneg (sub_nonneg.mpr hl) hp,pow_le_pow_left₀ (show 0 ≤ g by linarith) hg' 2]

theorem Vertical.ceiling (h : Vertical t α z m) (j : Turn t α)
    (hg : 1 ≤ g) : t^2*(m-1) ≤ (0.0205*g)^2 := by
  have hm : m-1 ≤ 0.998+11.25*(0.0205-t) := by
    linarith only [h.top j,(h.response j.pos.le j.top (h.wide j).2).2]
  have hp : 0 ≤ 0.998*(t+0.0205)-11.25*t^2 := by
    linarith only [j.pos,pow_le_pow_left₀ j.pos.le j.top 2]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg t),
    mul_nonneg (sub_nonneg.mpr j.top) hp,pow_le_pow_left₀ (by norm_num) hg 2]

theorem Vertical.persistent (h : Vertical t α z m) (j : Turn t α)
    (hg : 1 ≤ g) (hg' : g ≤ 1.00000001) {u : ℝ} (hu : 0 ≤ u)
    (hu' : (u*g)^2 = t^2*(m-1)) :
    0 < u ∧ u ≤ 0.0205 ∧ (1.001*t ≤ u ∨ 0.018 ≤ u) := by
  have gp : 0 < g := by linarith
  have hd : 1.001*t ≤ u ∨ 0.018 ≤ u := by
    rcases le_total t 0.018 with k|k
    · left
      apply (mul_le_mul_iff_left₀ gp).mp
      apply le_of_sq_le_sq _ (by positivity)
      exact (h.small j k hg hg').trans_eq hu'.symm
    right
    apply (mul_le_mul_iff_left₀ gp).mp
    apply le_of_sq_le_sq _ (by positivity)
    exact (h.large j k hg hg').trans_eq hu'.symm
  refine ⟨hd.elim (fun h₁ => ?_) (fun h₁ => ?_),?_,hd⟩
  · linarith only [h₁,j.pos]
  · linarith
  apply (mul_le_mul_iff_left₀ gp).mp
  exact le_of_sq_le_sq (hu'.trans_le (h.ceiling j hg)) (by positivity)

end AcceleratedCubic.Excursion
