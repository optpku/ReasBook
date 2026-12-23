/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic bounds required of the transverse strip
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 5000

variable {D h x y v : ℝ} {p q : State} {f : ℝ → ℝ → Jet} {c : ℝ → ℝ}

/-- Only the product of the width scale and the perturbation amplitude
affects the horizontal estimate. -/
structure Size (D h : ℝ) : Prop where
  pos : 0 < h
  tiny : h ≤ 1e-300
  relation : D*h = 1e-60

theorem Size.long (s : Size D h) : 1e30 ≤ D := by
  apply (mul_le_mul_iff_left₀ s.pos).mp
  linarith only [s.relation,s.tiny]

theorem Size.half (s : Size D h) : edge+20000 ≤ D/2 := by
  unfold edge
  linarith only [s.long]

theorem Size.early (s : Size D h) (hx : D/2 ≤ x) : base x ≤ 2e80*h := by
  have hp : 0 < x := by linarith only [hx,s.long]
  apply (div_le_iff₀ hp).mpr
  linarith only [s.relation,mul_le_mul_of_nonneg_right hx s.pos.le]

theorem Budget.global (g : Budget D h p) (s : Size D h) (hp : 0 ≤ p.X) :
    |p.U| ≤ 4e-32*h^2+1.28e-7*(base p.X)^3 := by
  unfold Budget at g
  linarith only [g,congrArg (· * h^2) s.relation,mul_nonneg (pow_nonneg s.pos.le 3) hp]

theorem Budget.initial (g : Budget D h p) (s : Size D h) (hp : D/2 ≤ p.X) :
    |p.U| ≤ 1e-20*h^2 := by
  have hx : 0 < p.X := by linarith only [s.long,hp]
  have he := pow_le_pow_left₀ (base_pos hx).le (s.early hp) 3
  linarith only [g.global s hx.le,he,mul_le_mul_of_nonneg_right s.tiny (sq_nonneg h),
    sq_nonneg h]

theorem Budget.interior (g : Budget D h p) (s : Size D h)
    (hp : edge - 2 ≤ p.X) (hv : h ≤ v) (hw : 0.018 ≤ v/base p.X) :
    |p.U| ≤ 0.08*v^2 := by
  have hx : 0 < p.X := by linarith only [hp,edge_wide]
  have ht := base_pos hx
  have he := pow_le_pow_left₀ (show 0 ≤ 0.018*base p.X by positivity)
    ((le_div_iff₀ ht).mp hw) 2
  linarith only [g.global s hx.le,he,mul_le_mul_of_nonneg_right (base_le hp)
    (sq_nonneg (base p.X)),pow_le_pow_left₀ s.pos.le hv 2,sq_nonneg v]

/-- Bounds on the actual derivative field in the region to the left
of the pulse. No orbit inequalities enter this definition. -/
structure Strip (f : ℝ → ℝ → Jet) (c : ℝ → ℝ) (D h : ℝ) : Prop where
  size : Size D h
  bounds : ∀ x, edge-2 ≤ x → x ≤ D+0.01 → 999*h ≤ c x ∧ c x ≤ base x
  exact : ∀ x, edge-2 ≤ x → x ≤ D/2 → c x = base x
  monotone : ∀ x y, edge-2 ≤ y → y ≤ x → x ≤ D → c x ≤ c y
  initial : ∀ x, D-5 ≤ x → x ≤ D+0.01 → c x ≤ 1001*h
  flat : ∀ x y, edge ≤ x → x ≤ D+0.01 → 0.67 ≤ x-y → x-y ≤ 1.34 →
    |c y-c x| ≤ 0.00000001*c x
  near : ∀ x y v, edge-2 ≤ x → x ≤ D-0.5 → 0.8*h ≤ v → v ≤ 0.022*c x →
    |y| ≤ 3*v → (f x y).Tube (c x) y v
  drift : ∀ x y, edge-2 ≤ x → x ≤ D-0.5 →
    1.5*|(f x y).gx| ≤ 1e28*h^3+0.75*(base x)^2*y^2/1e20

namespace Strip

variable (r : Strip f c D h)

include r

theorem pos (hl : edge-2 ≤ x) (hu : x ≤ D+0.01) : 0 < c x :=
  lt_of_lt_of_le (by have := r.size.pos; positivity) (r.bounds x hl hu).1

theorem speed (hl : edge-2 ≤ x) (hu : x ≤ D+0.01)
    (ht : v/c x ≤ 0.0205) : v ≤ 4.1 := by
  linarith only [(div_le_iff₀ (r.pos hl hu)).mp ht,(r.bounds x hl hu).2,base_le hl]

theorem slice (hl : edge ≤ p.X) (hu : p.X ≤ D+0.01) (hv : 0.8*h ≤ v)
    (ht : v/c p.X ≤ 0.0205) : Slice f c p v := by
  have hp := r.pos (show edge-2 ≤ p.X by linarith only [hl]) hu
  refine ⟨hp,r.speed (by linarith only [hl]) hu ht,fun x => r.flat p.X x hl hu,?_⟩
  intro x y hlo hhi hh
  refine r.near x y v (by linarith only [hl,hhi]) (by linarith only [hu,hlo]) hv ?_ hh
  linarith only [(div_le_iff₀ hp).mp ht,(abs_le.mp (r.flat _ _ hl hu hlo hhi)).1,hp]

theorem pay {u : Displacement} (j : Move f p q u)
    (hl : edge ≤ p.X) (hu : p.X ≤ D+0.01)
    (hb : Budget D h p)
    (hd : 0.67 ≤ p.X-q.X ∧ p.X-q.X ≤ 1.34)
    (hy : |q.Y| ≤ 0.000572*base q.X) :
    Budget D h q := by
  apply hb.next r.size.pos hl hd hy
  rw [j.u,sub_sub_cancel_left,abs_neg,abs_mul,abs_of_pos (show (0:ℝ) < 1.5 by norm_num)]
  exact r.drift _ _ (by linarith only [hl,hd.2]) (by linarith only [hu,hd.1])

end Strip

end AcceleratedCubic.Excursion
