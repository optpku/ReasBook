/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionStrip
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite excursion beyond the proposed error bound
-/

noncomputable section

namespace AcceleratedCubic.Excursion

/-- The last inequality records progress until the relative amplitude
has reached 0.018. It is needed only near the initial perturbation. -/
structure Flight (c : ℝ → ℝ) (D h : ℝ) (p : State) : Prop where
  left : edge - 2 ≤ p.X
  right : p.X ≤ D
  budget : Budget D h p
  band : ∃ ε v E, Band p (c p.X) ε v E ∧
    0.002 ≤ v/c p.X ∧ (0.018 ≤ v/c p.X ∨ 0.002+0.000001*(D-p.X-4) ≤ v/c p.X)

variable {p q : State} {u : Displacement} {c : ℝ → ℝ} {D h : ℝ} {f : ℝ → ℝ → Jet}

private theorem ready {x t : ℝ} (s : Size D h) (hx : x ≤ D/2)
    (hw : 0.018 ≤ t ∨ 0.002+0.000001*(D-x-4) ≤ t) : 0.018 ≤ t := by
  rcases hw with k|k
  · exact k
  linarith only [s.long,hx,k]

theorem Flight.advance (a : Flight c D h p) (r : Strip f c D h)
    (hp : edge ≤ p.X) (j : Move f p q u) :
    Flight c D h q ∧ q.X ≤ p.X - 0.67 := by
  obtain ⟨ε,v,E,b,ht,hw⟩ := a.band
  have hu : p.X ≤ D+0.01 := by linarith only [a.right]
  have hb := (r.bounds p.X a.left hu).1
  have hv : h ≤ v := by
    linarith only [(le_div_iff₀ b.stiffness).mp ht,hb,r.size.pos]
  have hi := r.slice hp hu (show 0.8*h ≤ v by linarith only [hv,r.size.pos]) b.rel
  have hd : |p.U| ≤ 0.08*v^2 := by
    rcases le_total (D/2) p.X with k|k
    · linarith only [a.budget.initial r.size k,pow_le_pow_left₀ r.size.pos.le hv 2,
        sq_nonneg v]
    apply a.budget.interior r.size a.left hv
    rw [← r.exact _ a.left k]
    exact ready r.size k hw
  obtain ⟨hd',ε',E',b',hw'⟩ := b.advance j hi hd (fun x hl hh =>
    r.monotone p.X x (by linarith only [hp,hh]) (by linarith only [hl]) a.right)
  have hq : edge-2 ≤ q.X := by linarith only [hp,hd'.2]
  have hq' : q.X ≤ D := by linarith only [a.right,hd'.1]
  have htop := b'.y_top (r.bounds _ hq (by linarith only [hq'])).2
  have hg := r.pay j hp hu a.budget hd' htop
  refine ⟨⟨hq,hq',hg,_,_,_,b',?_,?_⟩,by linarith only [hd'.1]⟩
  · rcases hw' with h'|h' <;> linarith only [ht,h']
  rcases hw' with k|k
  · rcases hw with k'|k'
    · left
      linarith only [k,k']
    · right
      linarith only [k,k',ht,hd'.2]
  exact Or.inl k

theorem Flight.finish (a : Flight c D h p) (r : Strip f c D h)
    (hp : p.X ≤ edge) {F : ℝ}
    (hf : 0.499*base p.X*p.Y^2 ≤ F) : 0.56 < F := by
  obtain ⟨ε,v,E,b,_,hw⟩ := a.band
  have hl : p.X ≤ D/2 := by linarith only [r.size.half,hp]
  rw [r.exact p.X a.left hl] at b hw
  exact b.final hp (by linarith only [a.left,edge_wide]) (ready r.size hl hw) hf

/-- Finite termination is proved from the horizontal decrement. The
number of iterations need not be represented by a machine integer. -/
theorem Flight.exit (r : Strip f c D h) {s : ℕ → State}
    (j : ∀ i, ∃ u, Move f (s i) (s (i+1)) u) (a : Flight c D h (s 0)) :
    ∃ i, Flight c D h (s i) ∧ (s i).X ≤ edge := by
  by_contra! hn
  have hi : ∀ i : ℕ, Flight c D h (s i) ∧ (s i).X ≤ (s 0).X-0.67*i := by
    intro i
    induction i with
    | zero => exact ⟨a,by norm_num⟩
    | succ i ih =>
      obtain ⟨u,hu⟩ := j i
      obtain ⟨h₁,h₂⟩ := ih.1.advance r (hn i ih.1).le hu
      exact ⟨h₁,by rw [Nat.cast_succ]; linarith only [h₂,ih.2]⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt (2*(s 0).X)
  linarith only [(hi n).2,hn n (hi n).1,hn',edge_wide,Nat.cast_nonneg (α:=ℝ) n]

theorem Flight.violation (r : Strip f c D h) {s : ℕ → State} {F : ℝ → ℝ → ℝ}
    (j : ∀ i, ∃ u, Move f (s i) (s (i+1)) u) (a : Flight c D h (s 0))
    (hf : ∀ x y, edge-2 ≤ x → x ≤ edge → |y| ≤ 0.000572*base x →
      0.499*base x*y^2 ≤ F x y) :
    ∃ n, 0.56 < F (s n).X (s n).Y := by
  obtain ⟨n,he,hx⟩ := exit r j a
  obtain ⟨ε,v,E,b,_⟩ := he.band
  have ht := b.y_top (r.bounds _ he.left (by linarith only [he.right])).2
  exact ⟨n,he.finish r hx (hf _ _ he.left hx ht)⟩

end AcceleratedCubic.Excursion
