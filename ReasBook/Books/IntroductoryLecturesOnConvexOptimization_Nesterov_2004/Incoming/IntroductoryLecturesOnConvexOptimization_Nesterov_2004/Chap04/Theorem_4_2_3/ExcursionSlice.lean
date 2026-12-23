/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing through one strip with a reversal of the dual component
-/

noncomputable section

namespace AcceleratedCubic.Excursion

/-- Information needed only in one short horizontal interval. -/
structure Slice (f : ℝ → ℝ → Jet) (c : ℝ → ℝ) (p : State) (v : ℝ) : Prop where
  pos : 0 < c p.X
  speed : v ≤ 4.1
  flat : ∀ x, 0.67 ≤ p.X-x → p.X-x ≤ 1.34 →
    |c x-c p.X| ≤ 0.00000001*c p.X
  tube : ∀ x y, 0.67 ≤ p.X-x → p.X-x ≤ 1.34 → |y| ≤ 3*v →
    (f x y).Tube (c x) y v

variable {p q : State} {u : Displacement} {f : ℝ → ℝ → Jet} {c : ℝ → ℝ} {ε v α : ℝ}

theorem Move.passage (j : Move f p q u)
    (s : Phase p ε v) (hn : Slice f c p v)
    (ha : 0.96 ≤ α ∧ α ≤ 2.2) (hy : p.byCoord = ε*α*v)
    (hw : |p.sx| ≤ 0.328) :
    ∃ z m, Passage p q (c p.X) (c q.X) ε v α z m := by
  have hv := s.pos
  have hc := hn.pos
  have hs := s.sign
  have hb : 0.67 ≤ p.X-p.bx ∧ p.X-p.bx ≤ 1.34 := by
    unfold State.bx
    constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2]
  have hα : 0 ≤ α := by linarith only [ha.1]
  have hi : |p.byCoord| ≤ 3*v := by
    rw [hy,abs_mul,abs_mul,abs_sign hs,abs_of_nonneg hα,abs_of_pos hv]
    linarith only [mul_le_mul_of_nonneg_right ha.2 hv.le,hv]
  have H := hn.tube _ _ hb.1 hb.2 hi
  have hj := j.solve
  rw [hy] at H hj
  obtain ⟨k,e,h⟩ := from_jet hv hc hs ha (hn.flat _ hb.1 hb.2) hj H
  have hu : |u.dx| ≤ 0.000002*v := hj.side hv H.convex H.drift H.cross
  have hx : 0.67 ≤ p.X-q.X ∧ p.X-q.X ≤ 1.34 := by
    rw [j.x,State.bx]
    constructor <;> linarith only [(abs_le.mp hw).1,(abs_le.mp hw).2,
      (abs_le.mp hu).1,(abs_le.mp hu).2,hn.speed]
  let z := (α*v-ε*u.dy)*c p.X/v^2
  let m := 1.5*ε*(f q.X q.Y).gy/v^2
  have hy₁ : q.Y = ε*(z*v^2/c p.X) := by
    rw [j.y,hy]
    unfold z
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hv).ne',mul_div_cancel_right₀ _ hc.ne']
    linarith only [congrArg (· * u.dy) hs]
  have hq : |q.Y| ≤ 3*v := by
    have he := h.displacement
    refine abs_le.mpr ?_
    have hu' : 0 ≤ ε*u.dy ∧ ε*u.dy ≤ α*v := by
      constructor
      · simpa using (le_div_iff₀ hv).mp h.sign
      apply (div_le_iff₀ hv).mp
      rw [he]
      linarith only [mul_nonneg h.amplitude.le h.z_nonneg]
    have hqy : ε*q.Y = α*v - ε*u.dy := by
      rw [j.y,hy]
      linarith only [congrArg (· * (α*v)) hs]
    have he' : |q.Y| = α*v-ε*u.dy := by
      have hd := congrArg abs hqy
      rw [abs_mul,abs_sign hs,one_mul,abs_of_nonneg (sub_nonneg.mpr hu'.2)] at hd
      exact hd
    have ht : |q.Y| ≤ 3*v := by
      linarith only [he',hu'.1,mul_le_mul_of_nonneg_right ha.2 hv.le,hv]
    exact abs_le.mp ht
  have hl := hn.flat _ hx.1 hx.2
  have hr : |c q.X/c p.X-1| ≤ 0.00000001 := by
    rw [div_sub_one hc.ne',abs_div,abs_of_pos hc]
    exact (div_le_iff₀ hc).mpr hl
  refine ⟨z,m,⟨by linarith only [(abs_le.mp hr).1],by linarith only [(abs_le.mp hr).2]⟩,
    ?_,hx,hy₁,?_⟩
  · refine after_jet hv hc hs hl h ?_
    have H' := hn.tube _ _ hx.1 hx.2 hq
    change (f q.X q.Y).Tube (c q.X) (ε*(z*v^2/c p.X)) v
    rw [← hy₁]
    exact H'
  · rw [j.v]
    unfold m
    field_simp
    linarith only [congrArg (· * (1.5*(f q.X q.Y).gy)) hs]

/-- Conditions common to each step after the onset of oscillation. -/
structure Band (p : State) (χ ε v E : ℝ) : Prop extends Phase p ε v where
  stiffness : 0 < χ
  position : p.Y = -ε*(E*(v/χ))*v
  rel : v/χ ≤ 0.0205
  interval : 1.2 ≤ E ∧ E ≤ 1.36

theorem Band.advance {E : ℝ} (h : Band p (c p.X) ε v E)
    (j : Move f p q u) (hn : Slice f c p v)
    (hw : |p.U| ≤ 0.08*v^2)
    (hc : ∀ x, 0.67 ≤ p.X-x → p.X-x ≤ 1.34 → c p.X ≤ c x) :
    (0.67 ≤ p.X-q.X ∧ p.X-q.X ≤ 1.34) ∧
    ∃ w e, Band q (c q.X) (-ε) w e ∧
      (1.001*(v/c p.X) ≤ w/c q.X ∨ 0.018 ≤ w/c q.X) := by
  have hs := h.toPhase
  have hi := hs.input hw h.rel hn.pos h.interval.1 h.interval.2
  obtain ⟨z,m,r⟩ := j.passage hs hn
    ⟨hi.alpha,by linarith only [hi.hi,hi.pos]⟩ (hs.height h.position)
    ((hs.x_bound hw).trans (by linarith only [hn.speed]))
  have hc' := hc _ r.drift.1 r.drift.2
  have hp := hn.pos.trans_le hc'
  have hg : 1 ≤ c q.X/c p.X := (one_le_div hn.pos).mpr hc'
  obtain ⟨hz,hz'⟩ := r.law.wide hi
  obtain ⟨hm,hl,hu⟩ := r.law.turn hi.pos.le hi.top hz hz' hg r.ratio.2
  have ht := hs.next hm r.force
  obtain ⟨_,hv,he⟩ := r.law.persistent hi hg r.ratio.2
    (div_pos ht.pos hp).le (Passage.scale hp hm)
  refine ⟨r.drift,_,_,⟨ht,hp,r.new_height hn.pos hp hm,hv,?_,?_⟩,he⟩
  · exact (le_div_iff₀ (sub_pos.mpr hm)).mpr (by rwa [mul_comm (c q.X / c p.X)])
  exact (div_le_iff₀ (sub_pos.mpr hm)).mpr (by rwa [mul_comm (c q.X / c p.X)])

end AcceleratedCubic.Excursion
