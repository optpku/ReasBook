/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionOnset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second reversal and entry into the sustained interval
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

variable {p q : State} {D h : ℝ} {c : ℝ → ℝ} {f : ℝ → ℝ → Jet} {u : Displacement}

theorem Reflected.launch (s : Reflected c D h p) (r : Strip f c D h) (j : Move f p q u) :
    Flight c D h q := by
  obtain ⟨v,E,hp,hv₀,hv₁,hE₀,hE₁,hy⟩ := s.phase
  have hh := r.size.pos
  have hl := s.horizontal.1
  have hu : p.X ≤ D+0.01 := by linarith only [s.horizontal.2]
  have hi : D/2 ≤ p.X := by linarith only [hl,r.size.long]
  have he : edge ≤ p.X := by linarith only [hi,r.size.half]
  have hv' : 0.8*h ≤ v := by linarith only [hv₀,hh]
  have hs : |p.U| ≤ 0.08*v^2 := by
    linarith only [s.budget.initial r.size hi,pow_le_pow_left₀ (by positivity) hv₀ 2,
      sq_nonneg h]
  have ht := (r.bounds p.X (by linarith only [he]) hu).1
  have hc := r.pos (show edge-2 ≤ p.X from by linarith only [he]) hu
  have ht' : v/c p.X ≤ 0.0029 := (div_le_iff₀ hc).mpr (by linarith only [hv₁,ht,hh])
  have hvp := div_pos hp.pos hc
  let a := v/p.rad-E*(v/c p.X)
  have ha : 0.997 ≤ a ∧ a ≤ 1 := by
    have h₁ : 0.9999 ≤ v/p.rad := by
      have hu' := pow_le_pow_left₀ (abs_nonneg _) (s.budget.initial r.size hi) 2
      rw [sq_abs] at hu'
      apply (le_div_iff₀ hp.nonzero).mpr
      apply le_of_sq_le_sq _ hp.pos.le
      apply le_of_sq_le_sq _ (sq_nonneg _)
      linarith only [hp.power,hu',pow_le_pow_left₀ (by positivity) hv₀ 4,pow_pos hp.pos 4]
    have h₂ := mul_le_mul hE₁ ht' hvp.le (by norm_num)
    unfold a
    exact ⟨by linarith only [h₁,h₂],
      by linarith only [(hp.small hs).2,mul_nonneg (show 0 ≤ E by linarith) hvp.le]⟩
  obtain ⟨z,m,hz⟩ := j.passage hp (r.slice he hu hv' (by linarith only [ht']))
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩ (hp.height hy)
    ((hp.x_bound hs).trans (by linarith only [hv₁,r.size.tiny]))
  have ho : D-3 ≤ q.X ∧ q.X ≤ D :=
    ⟨by linarith only [hl,hz.drift.2],by linarith only [hu,hz.drift.1]⟩
  have hq₁ : edge-2 ≤ q.X := by linarith only [ho.1,r.size.half,r.size.long]
  have hq₂ : q.X ≤ D+0.01 := by linarith only [ho.2]
  have hg := r.monotone p.X q.X hq₁ (by linarith only [hz.drift.1])
    (by linarith only [s.horizontal.2])
  obtain ⟨hm,hm',hE,hE'⟩ := hz.law.second hvp.le ht' ha.1 ha.2
    ((one_le_div hc).mpr hg) hz.ratio.2
  have hcp := r.pos hq₁ hq₂
  have hct := r.bounds _ hq₁ hq₂
  have hm₀ : 1 < m := by linarith
  let w := v*Real.sqrt (m-1)
  let A := c q.X/c p.X*z/(m-1)
  have hp' : Phase q (-(-1)) w := hp.next hm₀ hz.force
  have hsp := Real.sqrt_nonneg (m-1)
  have hsq := Real.sq_sqrt (sub_pos.mpr hm₀).le
  have hl' : 2.5*h ≤ w := by
    have hw : 1 ≤ Real.sqrt (m-1) := le_of_sq_le_sq (by linarith) hsp
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hw hp.pos.le,hv₀]
  have hu' : w ≤ 3.36*h := by
    have hw : Real.sqrt (m-1) ≤ 1.2 := le_of_sq_le_sq (by linarith) (by norm_num)
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hw hp.pos.le,hv₁,hh]
  have hg' := r.initial q.X (by linarith only [ho.1]) hq₂
  have hw : 0.002 ≤ w/c q.X :=
    (le_div_iff₀ hcp).mpr (by linarith only [hl',hg',hh])
  have hband : Band q (c q.X) (-(-1)) w A :=
    ⟨hp',hcp,hz.new_height hc hcp hm₀,
      (div_le_iff₀ hcp).mpr (by linarith only [hu',hct.1,hh]),hE,hE'⟩
  exact ⟨hq₁,ho.2,r.pay j he hu s.budget hz.drift (hband.y_top hct.2),
    _,_,_,hband,hw,Or.inr (by linarith only [hw,ho.1])⟩

theorem Fired.violation (r : Strip f c D h) {s : ℕ → State} {F : ℝ → ℝ → ℝ}
    (j : ∀ i, ∃ u, Move f (s i) (s (i+1)) u) {k : ℕ} (a : Fired D h (s k))
    (hf : ∀ x y, edge-2 ≤ x → x ≤ edge → |y| ≤ 0.000572*base x →
      0.499*base x*y^2 ≤ F x y) :
    ∃ n, 0.56 < F (s n).X (s n).Y := by
  obtain ⟨d,hd⟩ := j k
  obtain ⟨e,he⟩ := j (k+1)
  have hl := (a.reflect r hd).launch r he
  obtain ⟨i,hi⟩ := Flight.violation r (s:=fun i => s (k+2+i)) (fun i => j _) hl hf
  exact ⟨k+2+i,hi⟩

end AcceleratedCubic.Excursion
