/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionFlight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first reversal after the transverse impulse
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

variable {t α z m g : ℝ}

/-- The displacement immediately following the small, asymmetric perturbation. -/
theorem Vertical.first (h : Vertical t α z m)
    (ht : 0 ≤ t) (ht' : t ≤ 0.0009) (ha : 2.12 ≤ α) (ha' : α ≤ 2.15)
    (hg : 0.99999999 ≤ g) (hg' : g ≤ 1.00000001) :
    9.74 ≤ m ∧ m ≤ 10.36 ∧ 0.68 ≤ g*z/(m-1) ∧ g*z/(m-1) ≤ 0.8 := by
  have hz : 6.5 ≤ z := by
    apply h.lower ht (by linarith) (by norm_num) ha (by norm_num)
    unfold poly
    linarith only [ht',sq_nonneg t]
  have hz' : z ≤ 6.9 := by
    apply h.upper ht (by linarith) (by linarith) ha' (by norm_num)
    unfold poly
    linarith only [ht,pow_le_pow_left₀ ht ht' 2]
  have h₁ : 9.74 ≤ m := by
    linarith only [(abs_le.mp h.step).1,hz,mul_nonneg (sq_nonneg t) (sq_nonneg z)]
  have h₂ : m ≤ 10.36 := by
    have hi := pow_le_pow_left₀ (mul_nonneg ht h.range.1)
      (mul_le_mul ht' hz' h.range.1 (by norm_num)) 2
    linarith only [(abs_le.mp h.step).2,hz',hi]
  have hp : 0 < m-1 := by linarith
  refine ⟨h₁,h₂,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hg h.range.1,hz,h₂]
  linarith only [mul_le_mul_of_nonneg_right hg' h.range.1,hz',h₁]

theorem Vertical.second (h : Vertical t α z m)
    (ht : 0 ≤ t) (ht' : t ≤ 0.0029) (ha : 0.997 ≤ α) (ha' : α ≤ 1)
    (hg : 1 ≤ g) (hg' : g ≤ 1.00000001) :
    2.15 ≤ m ∧ m ≤ 2.24 ∧ 1.2 ≤ g*z/(m-1) ∧ g*z/(m-1) ≤ 1.36 := by
  have hz : 1.44 ≤ z := by
    apply h.lower ht (by linarith) (by norm_num) ha (by norm_num)
    unfold poly
    linarith only [ht',sq_nonneg t]
  have hz' : z ≤ 1.49 := by
    apply h.upper ht (by linarith) (by linarith) ha' (by norm_num)
    unfold poly
    linarith only [ht,pow_le_pow_left₀ ht ht' 2]
  have hu : t ≤ 0.0205 := by linarith
  obtain ⟨hm,hl,hh⟩ := h.turn ht hu (by linarith) hz' hg hg'
  obtain ⟨h₁,h₂⟩ := h.response ht hu hz'
  have hp := sub_pos.mpr hm
  rw [mul_comm z g] at hl hh
  exact ⟨by linarith,by linarith,(le_div_iff₀ hp).mpr hl,(div_le_iff₀ hp).mpr hh⟩

variable {p q : State} {D h v : ℝ} {c : ℝ → ℝ} {f : ℝ → ℝ → Jet} {u : Displacement}

structure Fired (D h : ℝ) (p : State) : Prop where
  horizontal : |p.X-D| ≤ 0.000001*h
  rise : 0.99999*h ≤ p.Y ∧ p.Y ≤ 1.00001*h
  dual : 0.77*h^2 ≤ p.V ∧ p.V ≤ 0.79*h^2
  budget : Budget D h p

structure Reflected (c : ℝ → ℝ) (D h : ℝ) (p : State) : Prop where
  horizontal : D-1.4 ≤ p.X ∧ p.X ≤ D-0.6
  phase : ∃ v E, Phase p (-1) v ∧ 2.5*h ≤ v ∧ v ≤ 2.8*h ∧ 0.68 ≤ E ∧ E ≤ 0.8 ∧
      p.Y = -(-1)*(E*(v/c p.X))*v
  budget : Budget D h p

theorem Budget.sharp (s : Budget D h p) (r : Size D h) (hx : D/2 ≤ p.X)
    (sp : Phase p 1 v) (hv : 0.8*h ≤ v) :
    0.99999 ≤ v/p.rad := by
  have hl := s.initial r hx
  have ha := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at ha
  have ht := pow_le_pow_left₀ (show 0 ≤ 0.8*h from by linarith only [r.pos]) hv 4
  apply (le_div_iff₀ sp.nonzero).mpr
  apply le_of_sq_le_sq _ sp.pos.le
  apply le_of_sq_le_sq _ (sq_nonneg v)
  linarith only [sp.power,ha,ht,pow_pos sp.pos 4]

theorem Fired.reflect (s : Fired D h p) (r : Strip f c D h) (j : Move f p q u) :
    Reflected c D h q := by
  have hh := r.size.pos
  have hl : D-0.01 ≤ p.X := by
    linarith only [(abs_le.mp s.horizontal).1,r.size.tiny]
  have hu : p.X ≤ D+0.01 := by
    linarith only [(abs_le.mp s.horizontal).2,r.size.tiny]
  have hi : D/2 ≤ p.X := by linarith only [hl,r.size.long]
  have he : edge ≤ p.X := by linarith only [hi,r.size.half]
  let v := Real.sqrt p.V
  have hv : 0 < p.V := by linarith only [s.dual.1,sq_pos_of_pos hh]
  have hp : Phase p 1 v := ⟨Real.sqrt_pos.mpr hv,by norm_num,by
    unfold v
    rw [one_mul,Real.sq_sqrt hv.le]⟩
  have hq : v^2 = p.V := Real.sq_sqrt hv.le
  have hv₀ : 0.877*h ≤ v := by
    apply le_of_sq_le_sq _ hp.pos.le
    linarith only [s.dual.1,hq,sq_nonneg h]
  have hv₁ : v ≤ 0.889*h := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [s.dual.2,hq,sq_nonneg h]
  have hv' : 0.8*h ≤ v := by linarith
  have hs : |p.U| ≤ 0.08*v^2 := by
    linarith only [s.budget.initial r.size hi,hq,s.dual.1,sq_nonneg h]
  have ht := (r.bounds p.X (by linarith only [he]) hu).1
  have hc := r.pos (show edge-2 ≤ p.X from by linarith only [he]) hu
  have ht' : v/c p.X ≤ 0.0009 := (div_le_iff₀ hc).mpr (by linarith only [hv₁,ht,hh])
  let a := p.Y/v + v/p.rad
  have ha : 2.12 ≤ a ∧ a ≤ 2.15 := by
    have h₁ : 1.121 ≤ p.Y/v :=
      (le_div_iff₀ hp.pos).mpr (by linarith only [hv₁,s.rise.1,hh])
    have h₂ : p.Y/v ≤ 1.15 :=
      (div_le_iff₀ hp.pos).mpr (by linarith only [hv₀,s.rise.2,hh])
    unfold a
    exact ⟨by linarith only [h₁,s.budget.sharp r.size hi hp hv'],
      by linarith only [h₂,(hp.small hs).2]⟩
  have hy : p.byCoord = 1*a*v := by
    rw [State.byCoord,hp.form]
    unfold a
    rw [one_mul,one_mul,add_mul,div_mul_cancel₀ _ hp.pos.ne']
  obtain ⟨z,m,hz⟩ := j.passage hp (r.slice he hu hv' (by linarith))
    ⟨by linarith only [ha.1],by linarith only [ha.2]⟩ hy
    ((hp.x_bound hs).trans (by linarith only [hv₁,r.size.tiny]))
  obtain ⟨hm,hm',hE,hE'⟩ := hz.law.first (div_pos hp.pos hc).le ht' ha.1 ha.2 hz.ratio.1 hz.ratio.2
  have ho : D-1.4 ≤ q.X ∧ q.X ≤ D-0.6 :=
    ⟨by linarith only [hl,hz.drift.2],by linarith only [hu,hz.drift.1]⟩
  have hq₁ : edge-2 ≤ q.X := by linarith only [ho.1,r.size.half,r.size.long]
  have hq₂ : q.X ≤ D+0.01 := by linarith only [ho.2]
  have hcp := r.pos hq₁ hq₂
  have hct := r.bounds _ hq₁ hq₂
  have hm₀ : 1 < m := by linarith
  let w := v*Real.sqrt (m-1)
  let E := c q.X/c p.X*z/(m-1)
  have hp' : Phase q (-1) w := hp.next hm₀ hz.force
  have hsp := Real.sqrt_nonneg (m-1)
  have hsq := Real.sq_sqrt (sub_pos.mpr hm₀).le
  have hl' : 2.5*h ≤ w := by
    have hw : 2.9 ≤ Real.sqrt (m-1) := le_of_sq_le_sq (by linarith) hsp
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hw hp.pos.le,hv₀,hh]
  have hu' : w ≤ 2.8*h := by
    have hw : Real.sqrt (m-1) ≤ 3.1 := le_of_sq_le_sq (by linarith) (by norm_num)
    unfold w
    linarith only [mul_le_mul_of_nonneg_left hw hp.pos.le,hv₁,hh]
  have hy' : q.Y = -(-1)*(E*(w/c q.X))*w := hz.new_height hc hcp hm₀
  refine ⟨ho,⟨w,E,hp',hl',hu',hE,hE',hy'⟩,r.pay j he hu s.budget hz.drift ?_⟩
  have ht₀ : 0 ≤ E := by unfold E; linarith only [hE]
  have hw := hp'.pos
  rw [hy',neg_neg,one_mul,abs_of_nonneg (by positivity)]
  have hd : w/c q.X ≤ 0.003 :=
    (div_le_iff₀ hcp).mpr (by linarith only [hu',hct.1,hh])
  have hw' : E ≤ 0.8 := hE'
  have hj := mul_le_mul hw' hd (div_pos hw hcp).le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hj hw.le,hct.1,hct.2,hu',hh]

end AcceleratedCubic.Excursion
